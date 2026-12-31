(*  Title:      rat_events.ML
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    RAT steps of LRAT proofs, replayed by the kernel.
*)

(*  RAT steps of LRAT proofs, replayed by the kernel.

    A RAT step adds C = p ∨ A (pivot p on var u).  It does not follow from the formula, so it is not derived:
    the atom of u is replaced by a fresh Free X with the equation (Kiesl, Rebola-Pardo, Heule, Biere, JAR 2020, §4.1)

      E:  X = (P ∨ Fc)      if p = +u          X = (P ∧ ¬Fc)     if p = -u

    where P is the current atom of u and Fc the balanced conjunction of the terms «a is false» (a ∈ A; True if A is
    empty).  In both cases the pivot literal now means «old p ∨ ¬A» and the new atom of u is X itself, so the clause
    representation of sat.ML (hypotheses: atoms or negated atoms) and the index table (X ↦ u) keep working.  Then

      the new clause     E, Fc, ¬X ⊢ False             (resp. E, Fc, X ⊢ False)
      a clause with p    its hypothesis ¬P (resp. P) is replaced by ¬X (resp. X)
      a clause with ¬p   D = ¬p ∨ B: resolved on u with the resolvent R ⊆ p ∨ A ∨ B (derived by the converter from
                         the hints of D's group), the hypotheses of A are discharged by Fc, and the two cases of X
                         give ¬p ∨ B over X; if C ∪ (D \ ¬p) is a tautology (a ∈ A, ¬a ∈ D), from F(a) and F(¬a).

    Which clauses: a backward plan keeps N, the clauses some needed later step consumes; at an event the clauses of
    N with var u are transported (the transport counts as a use for the release).  An event is replayed if its
    clause is needed or a clause with ¬p is needed after it (the converter has already given that clause its new
    literals); otherwise it is skipped and nothing changes version.  At the end the equations are closed in reverse
    order (implies_intr E, forall_intr X, forall_elim rhs, refl): the conclusion False and the remaining hypotheses
    do not mention X.  Nothing here is trusted: a wrong plan makes an inference fail.

    Packing: the atoms only change at events, so a first pass computes every (X, rhs).
    The replay assumes ONE hypothesis, the balanced conjunction of all the equations, and takes each equation as a
    projection of it: a clause carries one hypothesis more, not one per event it depends on.  Only at the very end
    the conjunction is rebuilt from the separate equations, which are then closed as above.
*)

structure RAT_Events =
struct

val report = Unsynchronized.ref (0, 0, 0, 0);  (* events replayed, positive, negative, tautological transports *)

fun lit_ord (i, j) = int_ord (abs i, abs j);

fun l_new_pos P X F = \<^instantiate>\<open>P and X and F in
  lemma \<open>X = (P \<or> F) \<Longrightarrow> F \<Longrightarrow> \<not> X \<Longrightarrow> False\<close> by blast\<close>
fun l_new_neg P X F = \<^instantiate>\<open>P and X and F in
  lemma \<open>X = (P \<and> \<not> F) \<Longrightarrow> F \<Longrightarrow> X \<Longrightarrow> False\<close> by blast\<close>
fun l_pos_pos P X F = \<^instantiate>\<open>P and X and F in
  lemma \<open>X = (P \<or> F) \<Longrightarrow> \<not> X \<Longrightarrow> \<not> P\<close> by blast\<close>
fun l_pos_neg P X F = \<^instantiate>\<open>P and X and F in
  lemma \<open>X = (P \<and> \<not> F) \<Longrightarrow> X \<Longrightarrow> P\<close> by blast\<close>
fun l_neg_pos P X F = \<^instantiate>\<open>P and X and F in
  lemma \<open>X = (P \<or> F) \<Longrightarrow> X \<Longrightarrow> (P \<Longrightarrow> False) \<Longrightarrow> (F \<Longrightarrow> False) \<Longrightarrow> False\<close>
  by blast\<close>
fun l_neg_neg P X F = \<^instantiate>\<open>P and X and F in
  lemma \<open>X = (P \<and> \<not> F) \<Longrightarrow> \<not> X \<Longrightarrow> (\<not> P \<Longrightarrow> False) \<Longrightarrow> (F \<Longrightarrow> False) \<Longrightarrow> False\<close>
  by blast\<close>
fun l_contr t = \<^instantiate>\<open>t in lemma \<open>\<not> t \<Longrightarrow> t \<Longrightarrow> False\<close> by (rule notE)\<close>
fun l_refl t = \<^instantiate>\<open>t in lemma \<open>(t::bool) = t\<close> by (rule refl)\<close>
fun l_conjI A B = \<^instantiate>\<open>A and B in lemma \<open>A \<Longrightarrow> B \<Longrightarrow> A \<and> B\<close> by (rule conjI)\<close>
fun l_conj1 A B = \<^instantiate>\<open>A and B in lemma \<open>A \<and> B \<Longrightarrow> A\<close> by (rule conjunct1)\<close>
fun l_conj2 A B = \<^instantiate>\<open>A and B in lemma \<open>A \<and> B \<Longrightarrow> B\<close> by (rule conjunct2)\<close>

fun bal_conj [] = \<^term>\<open>True\<close>
  | bal_conj [t] = t
  | bal_conj ts = let val (a, b) = chop (length ts div 2) ts in HOLogic.mk_conj (bal_conj a, bal_conj b) end;

fun judg th = HOLogic.dest_judgment (Thm.cprop_of th);

fun conj_intro [] = @{thm TrueI}
  | conj_intro [th] = th
  | conj_intro ths =
      let
        val (a, b) = chop (length ths div 2) ths
        val (ta, tb) = (conj_intro a, conj_intro b)
      in Thm.implies_elim (Thm.implies_elim (l_conjI (judg ta) (judg tb)) ta) tb end;

(* theorems of the k leaves of a balanced conjunction (same shape as bal_conj) *)
fun conj_leaves 0 _ = []
  | conj_leaves 1 th = [th]
  | conj_leaves k th =
      let
        val (A, B) = Thm.dest_binop (judg th)
        val a = k div 2
      in
        conj_leaves a (Thm.implies_elim (l_conj1 A B) th) @
        conj_leaves (k - a) (Thm.implies_elim (l_conj2 A B) th)
      end;

fun mp th ths = fold (fn a => fn t => Thm.implies_elim t a) ths th;

(* «finals» and «finish» for transformations (lrat_link).  With finals = [] the goal is the empty clause.  Otherwise
   the sids in finals are what the proof must deliver: they are marked needed, never released, and at the end
   «finish get atom_now» builds the conclusion from them; it must not mention the fresh atoms, because the equations are
   closed afterwards as usual (a conclusion that mentions one makes forall_intr fail). *)
fun run ctxt atab index_of_literal raw_of resolve n tab empty events =
  run_gen ctxt atab index_of_literal raw_of resolve n tab empty events [] (fn get => fn _ => fst (get empty))
and run_gen ctxt atab index_of_literal raw_of resolve n (tab : int list Inttab.table) empty
    (events : LRAT_Solver.rat_event list) finals finish =
  let
    val evtab = fold (fn (e : LRAT_Solver.rat_event) => Inttab.update (#sid e, e)) events Inttab.empty
    (* backward plan *)
    val need = Array.array (empty + 1, false)
    fun mark m = Array.update (need, m, true)
    val _ = if null finals then mark empty else List.app mark finals
    val performed = Unsynchronized.ref (Inttab.empty : (int * LRAT_Solver.occ_kind) list Inttab.table)
    fun back t =
      if t < n then ()
      else
        (case Inttab.lookup tab t of
          SOME ch => if Array.sub (need, t) then List.app mark ch else ()
        | NONE =>
            (case Inttab.lookup evtab t of
              NONE => ()
            | SOME e =>
                let
                  val tr = filter (fn (c, _) => c < t andalso Array.sub (need, c)) (#occ e)
                  val neg = exists (fn (_, LRAT_Solver.OPos) => false | _ => true) tr
                  val _ = List.app (fn (c, LRAT_Solver.OMissing) =>
                      raise THM ("RAT_Events: clause " ^ string_of_int c ^ " has the negated pivot of the RAT step " ^
                                 string_of_int t ^ " and no group", 0, [])
                    | _ => ()) tr
                in
                  if Array.sub (need, t) orelse neg then
                    (List.app (fn (_, LRAT_Solver.ONeg r) => mark r | _ => ()) tr;
                     performed := Inttab.update (t, tr) (!performed))
                  else ()
                end))
    val _ = List.app back (rev (n upto empty))
    (* forward operations and last uses *)
    fun consumed t =
      (case Inttab.lookup tab t of
        SOME ch => ch
      | NONE =>
          maps (fn (c, LRAT_Solver.ONeg r) => [c, r] | (c, _) => [c]) (the (Inttab.lookup (!performed) t)))
    val ops = filter (fn t => (Inttab.defined tab t andalso Array.sub (need, t)) orelse Inttab.defined (!performed) t)
      (n upto empty)
    val last = Array.array (empty + 1, ~1)
    val _ = List.app (fn t => List.app (fn d => Array.update (last, d, t)) (consumed t)) ops
    val _ = List.app (fn d => Array.update (last, d, ~2)) finals
    val live = Array.array (empty + 1, NONE : (thm * (int * cterm) list) option)
    fun get d =
      (case Array.sub (live, d) of
        SOME c => c
      | NONE =>
          if d < n then let val c = raw_of d in Array.update (live, d, SOME c); c end
          else raise THM ("RAT_Events: clause " ^ string_of_int d ^ " used after release", 0, []))
    val eall_ref = Unsynchronized.ref \<^term>\<open>True\<close>
    fun hyps_of th =
      sort (lit_ord o apply2 fst)
        (map_filter (fn ch =>
            if pointer_eq (Thm.term_of ch, !eall_ref) then NONE
            else Option.map (rpair ch) (index_of_literal ch)) (Thm.chyps_of th))
    fun put d th = Array.update (live, d, SOME (th, hyps_of th))
    (* the current atom of each var *)
    val nu = Unsynchronized.ref (Termtab.fold (fn (t, i) => Inttab.update (i, t)) (!atab) Inttab.empty)
    (* a DIMACS variable that is not in the CNF (an extension variable, e.g. from ppr2drat) has no atom until its
       first event: as a pivot it is read as False, so X = Fc (resp. X = False ∧ ¬Fc); elsewhere it is an error *)
    fun atom v = the (Inttab.lookup (!nu) v)
      handle Option.Option => raise THM ("RAT_Events: variable " ^ string_of_int v ^
        " is not in the CNF and no RAT step has defined it yet", 0, [])
    fun pivot_atom v = the_default \<^term>\<open>False\<close> (Inttab.lookup (!nu) v)
    fun fterm l = if l > 0 then HOLogic.mk_not (atom l) else atom (~ l)   (* «l is false» *)
    fun cprop t = Thm.cterm_of ctxt (HOLogic.mk_Trueprop t)
    fun ct t = Thm.cterm_of ctxt t
    val ne_ref = Unsynchronized.ref 0
    val closing = Unsynchronized.ref ([] : (cterm * cterm * cterm) list)   (* (X, rhs, E), most recent first *)
    (* first pass: the definition of every event, in replay order *)
    fun definition t =
      let
        val e : LRAT_Solver.rat_event = the (Inttab.lookup evtab t)
        val p = #pivot e
        val u = abs p
        val P = pivot_atom u
        val fts = map fterm (#rest e)
        val Fc = bal_conj fts
        val X = Free ("lrat_rat_" ^ string_of_int t, HOLogic.boolT)
        val rhs = if p > 0 then HOLogic.mk_disj (P, Fc) else HOLogic.mk_conj (P, HOLogic.mk_not Fc)
      in nu := Inttab.update (u, X) (!nu); (t, (P, fts, Fc, X, rhs)) end
    val nu_start = !nu
    val defs = map definition (filter_out (Inttab.defined tab) ops)
    val _ = nu := nu_start
    val eqs = map (fn (_, (_, _, _, X, rhs)) => HOLogic.mk_eq (X, rhs)) defs
    val Eall = bal_conj eqs
    val cEall = cprop Eall
    val _ = eall_ref := Thm.term_of cEall
    val deftab = Inttab.make (map2 (fn (t, d) => fn th => (t, (d, th))) defs
      (conj_leaves (length defs) (Thm.assume cEall)))
    val nops = length ops
    val progress = getenv "LRAT_PROGRESS" <> ""
    val t0 = Timing.start ()
    fun note s =
      if progress then
        File.append (Path.explode "/tmp/rat_progress.log") (s ^ ", " ^ Timing.message (Timing.result t0) ^ "\n")
      else ()
    val _ = note ("plan and definitions done: " ^ string_of_int nops ^ " ops, " ^ string_of_int (length defs) ^ " events")
    fun tick i =
      if i mod 1000 = 0 then
        note (string_of_int i ^ "/" ^ string_of_int nops ^ " ops, " ^ string_of_int (!ne_ref) ^ " events")
      else ()
    val (ne, npos, nneg, ntaut) = (ne_ref, Unsynchronized.ref 0, Unsynchronized.ref 0, Unsynchronized.ref 0)
    fun event t (e : LRAT_Solver.rat_event) tr =
      let
        val p = #pivot e
        val u = abs p
        val ((P, fts, Fc, X, rhs), thE) = the (Inttab.lookup deftab t)
        val cE = cprop (HOLogic.mk_eq (X, rhs))
        val (cP, cX, cF) = (ct P, ct X, ct Fc)
        val hold_pos = cprop (if p > 0 then HOLogic.mk_not P else P)   (* old hypotheses of the literals p, ¬p *)
        val hold_neg = cprop (if p > 0 then P else HOLogic.mk_not P)
        val hX_pos = cprop (if p > 0 then HOLogic.mk_not X else X)   (* new hypothesis of the literal p *)
        val hX_neg = cprop (if p > 0 then X else HOLogic.mk_not X)   (* new hypothesis of the literal ¬p *)
        val leaves = conj_leaves (length fts) (Thm.assume (cprop Fc))
        val _ = atab := Termtab.update (X, u) (!atab)
        val newc =
          mp ((if p > 0 then l_new_pos else l_new_neg) cP cX cF)
            [thE, conj_intro (map (Thm.assume o cprop) fts), Thm.assume hX_pos]
        fun transport (c, kind) =
          let
            val (thc, hc) = get c
            val th =
              (case kind of
                LRAT_Solver.OPos =>
                  (Unsynchronized.inc npos;
                   Thm.implies_elim (Thm.implies_intr hold_pos thc)
                     (mp ((if p > 0 then l_pos_pos else l_pos_neg) cP cX cF) [thE, Thm.assume hX_pos]))
              | _ =>
                  let
                    val th1 = Thm.implies_intr hold_neg thc
                    val q =
                      (case kind of
                        LRAT_Solver.ONeg r =>
                          let val (thr, hr) = get r in
                            Unsynchronized.inc nneg;
                            if exists (fn (h, _) => abs h = u) hr then fst (resolve (thc, hc) (thr, hr)) else thr
                          end
                      | LRAT_Solver.OTaut a =>
                          let val ta = atom (abs a) in
                            Unsynchronized.inc ntaut;
                            mp (l_contr (ct ta)) [Thm.assume (cprop (HOLogic.mk_not ta)), Thm.assume (cprop ta)]
                          end
                      | _ => raise THM ("RAT_Events: no transport for clause " ^ string_of_int c, 0, []))
                    val q' = fold2 (fn f => fn leaf => fn q =>
                        Thm.implies_elim (Thm.implies_intr (cprop f) q) leaf) fts leaves q
                    val th2 = Thm.implies_intr (cprop Fc) q'
                  in mp ((if p > 0 then l_neg_pos else l_neg_neg) cP cX cF) [thE, Thm.assume hX_neg, th1, th2] end)
          in put c th end
      in
        Unsynchronized.inc ne;
        List.app transport tr;
        put t newc;
        nu := Inttab.update (u, X) (!nu);
        closing := (cX, ct rhs, cE) :: !closing
      end
    fun op_at t =
      let
        val _ =
          (case Inttab.lookup tab t of
            SOME ch =>
              (case map get ch of
                c0 :: cs => Array.update (live, t, SOME (fold (fn c' => fn acc => resolve acc c') cs c0))
              | [] => raise THM ("RAT_Events: empty chain", 0, []))
          | NONE => event t (the (Inttab.lookup evtab t)) (the (Inttab.lookup (!performed) t)))
      in
        List.app (fn d => if Array.sub (last, d) = t andalso d <> t then Array.update (live, d, NONE) else ())
          (consumed t)
      end
    val _ = fold (fn t => fn i => (op_at t; tick (i + 1); i + 1)) ops 0
    val _ = note "replay done, unpacking the equations"
    val th = finish get (Inttab.lookup (!nu))
    val _ = note "conclusion built"
    (* closing by SEGMENTS.  forall_intr checks every hypothesis for X, so closing the equations one by one on the
       main theorem costs events × (size of the hypotheses): Keller's 186 026 events with a CNF of 200 339 clauses as a
       hypothesis stayed there for good, after a replay of 12 s.  Now a segment of equations Eq = E_1 ∧ … ∧ E_s is closed
       once, in a lemma with a free conclusion Y and nothing else among its hypotheses,
           L: (⋀X_1 … X_s. Eq ⟹ Y) ⟹ Y
       and the main theorem touches each segment twice: generalize (one pass over the hypotheses for s variables, into
       schematic ones, for which forall_intr does not look at them) and implies_elim with L at Y := its conclusion. *)
    val segments = chop_groups 256 (rev (!closing))
    val term_of_E = fn (_, _, cE) => HOLogic.dest_Trueprop (Thm.term_of cE)
    val cEqs = map (fn g => cprop (bal_conj (map term_of_E g))) segments
    val th = Thm.implies_elim (Thm.implies_intr cEall th)
      (conj_intro (flat (map2 (fn g => fn cEq => conj_leaves (length g) (Thm.assume cEq)) segments cEqs)))
    val cY = ct (Free ("lrat_Y", HOLogic.boolT))
    fun close_segment (g, cEq) th =
      let
        val Xs = map (fn (cX, _, _) => Thm.term_of cX) g
        val concl = judg th
        val cP = Thm.cterm_of ctxt (fold_rev Logic.all Xs
          (Logic.mk_implies (Thm.term_of cEq, HOLogic.mk_Trueprop (Thm.term_of cY))))
        val body = fold (fn (cX, _, _) => Thm.forall_elim cX) g (Thm.assume cP)
        val y = Thm.implies_elim body (conj_intro (map (fn (_, _, cE) => Thm.assume cE) g))
        val y = fold (fn (cX, crhs, cE) => fn t =>
            Thm.implies_elim (Thm.forall_elim crhs (Thm.forall_intr cX (Thm.implies_intr cE t)))
              (l_refl crhs)) (rev g) y
        val lemma = Thm.forall_elim concl (Thm.forall_intr cY (Thm.implies_intr cP y))
        val t1 = Thm.implies_intr cEq th
        val idx = Thm.maxidx_of t1 + 1
        val names = map (fst o dest_Free) Xs
        val t2 = Thm.generalize (Names.empty, Names.make_set names) idx t1
        val t3 = fold_rev (fn X => Thm.forall_intr (ct (Var ((fst (dest_Free X), idx), HOLogic.boolT)))) Xs t2
      in Thm.implies_elim lemma t3 end
    val th = fold close_segment (rev (segments ~~ cEqs)) th
    val _ = note "closing done"
  in
    report := (!ne, !npos, !nneg, !ntaut);
    th
  end;

end;
