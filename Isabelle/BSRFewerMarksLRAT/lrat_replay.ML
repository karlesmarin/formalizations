(*  Title:      lrat_replay.ML
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Forward replay of LRAT proofs in the kernel, and the commands lrat_import and relatives.
*)

(*  Forward LCF replay of LRAT proofs with release at last use (improvement 1 over HOL/Tools/sat.ML).

    sat.ML (Weber and Amjad 2009) replays backwards and lazily, and keeps the theorem of every proved
    clause until the end, so memory grows with the whole needed proof.  Here a cheap pass over
    integers first computes which derived clauses are needed for the empty clause and, for each
    clause, the step that uses it last.  The replay then goes forwards and drops every clause
    theorem right after its last use, so the live set is bounded by the needed clauses that are
    still to be used.  The clause representation and the resolution step are those of sat.ML
    ("CNF sequent": [C_1 && ... && C_n, literals] |- False), adapted here because sat.ML does not
    export them.  As in sat.ML, nothing outside the kernel is trusted.
*)

structure LRAT_Replay =
struct

val counter = Unsynchronized.ref 0;
val peak_live = Unsynchronized.ref 0;
val parallel = Unsynchronized.ref false;  (* improvement 2: level-parallel replay *)
val parallel_min_width = Unsynchronized.ref 256;
val levels_report = Unsynchronized.ref (0, 0);  (* (number of levels, widest level) of the last parallel replay *)

fun lit_ord (i, j) = int_ord (abs i, abs j);

(* resolution of two raw clauses, as resolve_raw_clauses in sat.ML (binary step) *)
fun resolve (c1, hyps1) (c2, hyps2) =
  let
    fun merge xs [] = xs
      | merge [] ys = ys
      | merge (x :: xs) (y :: ys) =
          (case lit_ord (apply2 fst (x, y)) of
            LESS => x :: merge xs (y :: ys)
          | EQUAL =>
              (* the same index must be the same atom: with RAT events two versions of a variable must never meet
                ; the kernel keeps both hypotheses, so a silent merge would only hide the mix *)
              if fst x = fst y andalso Thm.term_of (snd x) aconv Thm.term_of (snd y) then x :: merge xs ys
              else raise THM ("LRAT_Replay: two versions of variable " ^ string_of_int (abs (fst x)) ^ " meet", 0, [])
          | GREATER => y :: merge (x :: xs) ys)
    fun find ([], _) _ = raise THM ("LRAT_Replay: no literal for resolution", 0, [])
      | find (_, []) _ = raise THM ("LRAT_Replay: no literal for resolution", 0, [])
      | find (h1 :: t1, h2 :: t2) acc =
          (case lit_ord (apply2 fst (h1, h2)) of
            LESS => find (t1, h2 :: t2) (h1 :: acc)
          | EQUAL =>
              let val ((i1, ch1), (i2, ch2)) = (h1, h2) in
                if i1 = ~ i2 then (i1 < 0, ch1, ch2, rev acc @ merge t1 t2)
                else find (t1, t2) (h1 :: acc)
              end
          | GREATER => find (h1 :: t1, t2) (h2 :: acc))
    val (neg1, hyp1, hyp2, new_hyps) = find (hyps1, hyps2) []
    val c1' = Thm.implies_intr hyp1 c1
    val c2' = Thm.implies_intr hyp2 c2
    val P = HOLogic.dest_judgment (if neg1 then hyp2 else hyp1)
    val res_thm =
      \<^instantiate>\<open>P in
        lemma \<open>(P \<Longrightarrow> False) \<Longrightarrow> (\<not> P \<Longrightarrow> False) \<Longrightarrow> False\<close> by (rule case_split)\<close>
    val c = Thm.implies_elim (Thm.implies_elim res_thm (if neg1 then c2' else c1')) (if neg1 then c1' else c2')
  in Unsynchronized.inc counter; (c, new_hyps) end;

(* which derived clauses are needed, and the step at which each clause is used for the last time *)
fun plan n (tab : int list Inttab.table) empty =
  let
    fun visit s needed =
      if s < n orelse Inttab.defined needed s then needed
      (* RAT event sids have no chain: here they are leaves (only the reports of lrat_import/lrat_cube use this plan
         when there are events; the replay uses RAT_Events' own plan) *)
      else fold visit (the_default [] (Inttab.lookup tab s)) (Inttab.update (s, ()) needed)
    val needed = visit empty Inttab.empty
    val steps = Inttab.keys needed  (* increasing = forward order of the LRAT proof *)
    val last = fold (fn s => fold (fn m => Inttab.update (m, s)) (the_default [] (Inttab.lookup tab s))) steps
      Inttab.empty
  in (steps, last) end;

fun replay ctxt atom_table orig n proof = replay_raw ctxt atom_table (CNF.clause2raw_thm ctxt o orig) n proof
(* raw0 i: the RAW theorem of original clause i («[¬l1, …, ¬lk] ⊢ False»); lrat_cover passes the cube
   theorems themselves, which already have that form *)
and replay_raw ctxt atom_table raw0 n (tab, empty, events) =
  let
    val atab = Unsynchronized.ref atom_table   (* RAT events add their fresh atoms X ↦ var *)
    fun index_of_literal chyp =
      (case (HOLogic.dest_Trueprop o Thm.term_of) chyp of
        (Const (\<^const_name>\<open>Not\<close>, _) $ atom) => SOME (~ (the (Termtab.lookup (!atab) atom)))
      | atom => SOME (the (Termtab.lookup (!atab) atom)))
      handle TERM _ => NONE | Option.Option => NONE
    fun raw_of i =
      let
        val raw = raw0 i  (* called only for clauses the proof uses *)
        val hyps = sort (lit_ord o apply2 fst)
          (map_filter (fn ch => Option.map (rpair ch) (index_of_literal ch)) (Thm.chyps_of raw))
      in (raw, hyps) end
    (* with RAT events the plan is RAT_Events' own (event sids are not chains) *)
    val (steps, last) = if null events then plan n tab empty else ([], Inttab.empty)
    val live = Unsynchronized.ref (Inttab.empty : (thm * (int * cterm) list) Inttab.table)
    fun get m =
      (case Inttab.lookup (!live) m of
        SOME c => c
      | NONE =>
          if m < n then let val c = raw_of m in live := Inttab.update (m, c) (!live); c end
          else raise THM ("LRAT_Replay: clause " ^ string_of_int m ^ " used after release", 0, []))
    fun step s =
      let
        val chain = the (Inttab.lookup tab s)
        val c = (case map get chain of c0 :: cs => fold (fn c' => fn acc => resolve acc c') cs c0
                   | [] => raise THM ("LRAT_Replay: empty chain", 0, []))
        (* With proof terms on, Thm.implies_intr walks the WHOLE proof term of the clause
           (Proofterm.gen_implies_intr_proof / abshyp), which contains the whole derivation history:
           quadratic or worse.  Boxing each derived clause (Thm.close_derivation makes a PThm node
           applied to its hyps) stops that walk at the box: every later step only sees a pointer. *)
        val c = if Proofterm.any_proofs_enabled () then apfst (Thm.close_derivation \<^here>) c else c
        val _ = live := Inttab.update (s, c) (!live)
        val _ = peak_live := Int.max (!peak_live, Inttab.size (!live))
        val _ = List.app (fn m => if Inttab.lookup last m = SOME s then live := Inttab.delete_safe m (!live) else ())
          (distinct (op =) chain)
      in () end
    val _ = (counter := 0; peak_live := 0)
    (* Improvement 2: steps grouped by level (1 + the highest level of the derived clauses they use);
       the steps of one level are independent and are resolved with Par_List.map (theorems are immutable values,
       so this is safe); then inserted, and released after their last use, as in the sequential replay. *)
    fun level_of tab_levels s =
      fold (fn m => fn acc => if m < n then acc else Int.max (acc, 1 + the (Inttab.lookup tab_levels m)))
        (the (Inttab.lookup tab s)) 0
    fun run_parallel () =
      let
        val levels = fold (fn s => fn t => Inttab.update (s, level_of t s) t) steps Inttab.empty
        val by_level = Inttab.fold (fn (s, l) => Inttab.map_default (l, []) (cons s)) levels Inttab.empty
        (* last use BY LEVEL (the sequential «last» is by step id; a later step can sit at a lower level,
           run first, and release a clause that a higher level still needs: «used after release») *)
        val last_level = fold (fn s => fn t =>
            let val l = the (Inttab.lookup levels s)
            in fold (fn m => Inttab.map_default (m, l) (fn l' => Int.max (l, l'))) (the (Inttab.lookup tab s)) t end)
          steps Inttab.empty
        fun do_level (lv, ss) =
          let
            val ss = sort int_ord ss
            val _ = List.app (fn s => List.app (fn m => ignore (get m)) (the (Inttab.lookup tab s))) ss
            val snapshot = !live
            fun get_ro m = the (Inttab.lookup snapshot m)
            fun resolve_step s =
              let
                val chain = the (Inttab.lookup tab s)
                val c = (case map get_ro chain of c0 :: cs => fold (fn c' => fn acc => resolve acc c') cs c0
                           | [] => raise THM ("LRAT_Replay: empty chain", 0, []))
              in (s, if Proofterm.any_proofs_enabled () then apfst (Thm.close_derivation \<^here>) c else c) end
            (* 32 071 levels in PHP(10,9) (mean width ~115): a barrier per level cost more than it saved;
               only wide levels go parallel *)
            val res = (if length ss >= !parallel_min_width then Par_List.map else map) resolve_step ss
          in
            List.app (fn (s, c) => live := Inttab.update (s, c) (!live)) res;
            peak_live := Int.max (!peak_live, Inttab.size (!live));
            List.app (fn s => List.app (fn m =>
                if Inttab.lookup last_level m = SOME lv then live := Inttab.delete_safe m (!live) else ())
              (distinct (op =) (the (Inttab.lookup tab s)))) ss
          end
        val _ = levels_report := (Inttab.size by_level, Inttab.fold (fn (_, ss) => Integer.max (length ss)) by_level 0)
      in List.app do_level (Inttab.dest by_level) end  (* Inttab.dest: ascending levels *)
    (* the sequential replay on DENSE indices: originals 0 … n-1, the p-th needed step n + p.  Chains
       are translated once; the live clauses and the last use are arrays, so the inner loop does no table lookups
       (tables were 27 % of the time of a Keller cube). *)
    fun run_dense () =
      let
        val nsteps = length steps
        val pos = fold (fn (p, s) => Inttab.update (s, p)) (map_index I steps) Inttab.empty
        fun dense m = if m < n then m else n + the (Inttab.lookup pos m)
        val chains = Array.fromList (map (fn s => map dense (the (Inttab.lookup tab s))) steps)
        val last_a = Array.array (n + nsteps, ~1)
        val _ = Array.appi (fn (p, ch) => List.app (fn d => Array.update (last_a, d, p)) ch) chains
        val live_a = Array.array (n + nsteps, NONE : (thm * (int * cterm) list) option)
        val nlive = Unsynchronized.ref 0
        fun put d c = (Array.update (live_a, d, SOME c); Unsynchronized.inc nlive; ())
        fun get_d d =
          (case Array.sub (live_a, d) of
            SOME c => c
          | NONE =>
              if d < n then let val c = raw_of d in put d c; c end
              else raise THM ("LRAT_Replay: clause " ^ string_of_int d ^ " used after release", 0, []))
        fun step_d p =
          let
            val ch = Array.sub (chains, p)
            val c = (case map get_d ch of c0 :: cs => fold (fn c' => fn acc => resolve acc c') cs c0
                       | [] => raise THM ("LRAT_Replay: empty chain", 0, []))
            val c = if Proofterm.any_proofs_enabled () then apfst (Thm.close_derivation \<^here>) c else c
          in
            put (n + p) c;
            peak_live := Int.max (!peak_live, !nlive);
            List.app (fn d => if Array.sub (last_a, d) = p andalso is_some (Array.sub (live_a, d))
                              then (Array.update (live_a, d, NONE); nlive := !nlive - 1) else ()) ch
          end
        val _ = if Inttab.lookup pos empty = SOME (nsteps - 1) then ()
                else raise THM ("LRAT_Replay: the empty clause is not the last needed step", 0, [])
        val _ = List.app step_d (0 upto nsteps - 1)
      in fst (the (Array.sub (live_a, n + nsteps - 1))) end
  in
    if not (null events) then RAT_Events.run ctxt atab index_of_literal raw_of resolve n tab empty events
    else if !parallel then (run_parallel (); fst (the (Inttab.lookup (!live) empty)))
    else run_dense ()
  end;

(* replay of a transformation (RAT_Events.run_gen with finals and finish) on the raw theorems raw0 *)
fun replay_open ctxt atom_table raw0 n (tab, empty, events) finals finish =
  let
    val atab = Unsynchronized.ref atom_table
    fun index_of_literal chyp =
      (case (HOLogic.dest_Trueprop o Thm.term_of) chyp of
        (Const (\<^const_name>\<open>Not\<close>, _) $ atom) => SOME (~ (the (Termtab.lookup (!atab) atom)))
      | atom => SOME (the (Termtab.lookup (!atab) atom)))
      handle TERM _ => NONE | Option.Option => NONE
    fun raw_of i =
      let
        val raw = raw0 i
        val hyps = sort (lit_ord o apply2 fst)
          (map_filter (fn ch => Option.map (rpair ch) (index_of_literal ch)) (Thm.chyps_of raw))
      in (raw, hyps) end
  in RAT_Events.run_gen ctxt atab index_of_literal raw_of resolve n tab empty events finals finish end;

fun lrat_thm ctxt prems =
  let
    val nontrivial = filter (not o CNF.clause_is_trivial o HOLogic.dest_Trueprop o Thm.term_of) prems
    val sorted = sort Thm.fast_term_ord nontrivial
    val (fms, atom_table) =
      fold_map (Prop_Logic.prop_formula_of_term o HOLogic.dest_Trueprop o Thm.term_of) sorted Termtab.empty
    val fm = Prop_Logic.all fms
    val cls = LRAT_Solver.clauses_of fm
    val text = LRAT_Solver.dimacs cls
    val base = "lrat_" ^ Message_Digest.rep (SHA1.digest text)
    val cnf = Path.append (!LRAT_Solver.dir) (Path.basic (base ^ ".cnf"))
    val prf = Path.append (!LRAT_Solver.dir) (Path.basic (base ^ ".lrat"))
    val _ = if LRAT_Solver.proof_exists prf then ()   (* <base>.lrat or <base>.lrat.xz *)
      else (File.write cnf text; error ("LRAT_Replay: no proof for this formula; wrote " ^ Path.print cnf))
    val proof = LRAT_Solver.convert_file cls prf
    val clauses_thm = Conjunction.intr_balanced (map Thm.assume sorted)
    val clauses_cprop = Thm.cprop_of clauses_thm
    val orig = Conjunction.elim_balanced (length sorted) (Thm.assume clauses_cprop)
    val raw = replay ctxt atom_table (nth orig) (length sorted) proof
  in Thm.implies_elim (Thm.implies_intr clauses_cprop raw) clauses_thm end;

fun tac ctxt i =
  Subgoal.FOCUS (fn {context = ctxt', prems, ...} =>
    resolve_tac ctxt' [lrat_thm ctxt' (map Thm.cprop_of prems)] 1) ctxt i;

(* Improvement 4: the problem stays in HOL.  Files <base>.cnf (DIMACS), <base>.lrat (its proof) and
   <base>.atoms (one line per variable: «i<TAB>term», a boolean HOL term over the context) in LRAT_Solver.dir.
   Only the original clauses the refutation USES are stated, as HOL disjunctions of those atoms, and each one is
   proved from the chained facts by «auto simp: thms»: the encoding lemma is checked clause by clause in the
   kernel, and a clause that does not follow from the problem makes the method fail, naming the clause. *)

fun read_dimacs text =
  let
    val toks = maps (fn l => if l = "" orelse String.isPrefix "c" l orelse String.isPrefix "p" l then []
                             else String.tokens Char.isSpace l) (split_lines text)
    fun go [] cur acc = rev (if null cur then acc else rev cur :: acc)
      | go (t :: ts) cur acc =
          let val i = LRAT_Solver.to_int t in if i = 0 then go ts [] (rev cur :: acc) else go ts (i :: cur) acc end
  in go toks [] [] end;

fun read_atoms ctxt text =
  fold (fn l => fn tab =>
    (case first_field "\t" l of
      SOME (i, s) =>
        Inttab.update (LRAT_Solver.to_int i,
          Syntax.check_term ctxt (Type.constraint HOLogic.boolT (Syntax.parse_term ctxt s))) tab
    | NONE => tab)) (filter (fn l => l <> "") (split_lines text)) Inttab.empty;

(* Clause schemas.  A schema is a fact «P1 ⟹ … ⟹ Pm ⟹ False» with schematic variables, atoms first
   (e.g. «⟦f p = h; f q = h; p ≤ 5; q ≤ 5; p ≠ q⟧ ⟹ False»).  For a clause ¬a1 ∨ … ∨ ¬ak ∨ b1 ∨ …, its premises
   are matched (first-order) against the atoms a_i, trying every assignment; each full match gives a ground
   instance, and «force» closes the clause from it.  Automation cannot find these instances by itself: it would
   have to chain f 1 = 3 and f 4 = 3 into f 1 = f 4 (measured: force, auto, blast, fastforce, smt all fail). *)
fun schema_instances ctxt schema atoms =
  let
    val thy = Proof_Context.theory_of ctxt
    val prems = Logic.strip_imp_prems (Thm.prop_of schema)
    fun go [] env = [env]
      | go (p :: ps) env =
          let
            val p' = HOLogic.dest_Trueprop (Envir.subst_term (Envir.type_env env, Envir.term_env env) p)
              handle TERM _ => p
            val tries = map_filter (fn a => SOME (Pattern.match thy (p', a) (Envir.type_env env, Envir.term_env env))
                                             handle Pattern.MATCH => NONE) atoms
          in
            if null tries then go ps env   (* a guard (p ≤ 5, p ≠ q): left to force once the atoms are fixed *)
            else maps (fn (tyenv, tenv) => go ps (Envir.Envir {maxidx = Envir.maxidx_of env, tenv = tenv,
                                                               tyenv = tyenv})) tries
          end
    val envs = take 24 (go prems (Envir.empty (Thm.maxidx_of schema)))
  in
    map_filter (fn env =>
      let val insts = map (fn (xi, (T, t)) => ((xi, T), Thm.cterm_of ctxt t)) (Vartab.dest (Envir.term_env env))
      in SOME (Thm.instantiate (TVars.empty, Vars.make insts) schema) handle THM _ => NONE | TYPE _ => NONE end)
      envs
  end;

(* encoding by KNOWN instances (Schur, Ramsey, van der Waerden, Keller…): the author knows which instance of
   each schema gives each clause, so nothing is searched.  instances ctxt th names tuples: for each tuple of natural
   numbers, instantiate the schematic variables «names» of th (in that order) with those numerals and prove every
   premise, now ground, by simp; the conclusions are returned unchanged (e.g. «¬ f 3 = 2 ∨ ¬ f 5 = 2 ∨ ¬ f 8 = 2»).
   A premise simp cannot prove raises an error naming the tuple: a wrong range in the theory, not a silent drop. *)
fun instances ctxt th names tuples =
  let
    val vars = Term.add_vars (Thm.prop_of th) []
    fun var_of nm = (case find_first (fn ((x, _), _) => x = nm) vars of SOME v => v
                     | NONE => error ("instances: no schematic variable ?" ^ nm))
    val vs = map var_of names
    fun one tup =
      let
        val insts = map2 (fn (xi, T) => fn k => (xi, Thm.cterm_of ctxt (HOLogic.mk_number T k))) vs tup
        val th1 = Drule.infer_instantiate ctxt insts th
        fun discharge t =
          (case Thm.prems_of t of
            [] => t
          | p :: _ =>
              let val pt = Goal.prove ctxt [] [] p (fn _ => simp_tac ctxt 1)
                    handle ERROR msg => error ("instances: premise not proved by simp for " ^
                                               ML_Syntax.print_list string_of_int tup ^ ": " ^ msg)
              in discharge (Thm.implies_elim t pt) end)
      in discharge th1 end
  in map one tuples end;

fun enc_thm ctxt base facts meth =
  let
    val f = fn ext => Path.append (!LRAT_Solver.dir) (Path.basic (base ^ ext))
    val cls = read_dimacs (File.read (f ".cnf"))
    val atoms = read_atoms ctxt (File.read (f ".atoms"))
    val atom_of = fn v => (case Inttab.lookup atoms v of SOME t => t
                           | NONE => error ("lrat_enc: variable " ^ string_of_int v ^ " has no atom"))
    val atom_table = Inttab.fold (fn (i, t) => Termtab.update (t, i)) atoms Termtab.empty
    val lit = fn l => if l > 0 then atom_of l else HOLogic.mk_not (atom_of (~ l))
    val proof = LRAT_Solver.convert_file cls (f ".lrat")
    val proved = Unsynchronized.ref 0
    val cache = Unsynchronized.ref (Inttab.empty : thm Inttab.table)
    fun orig i =
      (case Inttab.lookup (!cache) i of
        SOME th => th
      | NONE =>
          let
            val goal = HOLogic.mk_Trueprop (Library.foldr1 HOLogic.mk_disj (map lit (nth cls i)))
            (* one prover after another, each with a time limit (auto alone split the range hypothesis
               into 5^k cases and never ended); force first: it instantiates quantifiers and does the arithmetic *)
            (* with ALL the hypotheses inserted, force splits the disjunctive ones and runs out of time on a
               clause that follows from one hypothesis alone: try each hypothesis on its own first, then all *)
            val motivos = Unsynchronized.ref ([] : string list)
            (* the user's Isar method, as in «using fs by meth» (Goal.prove + force_tac with the fact
               inserted hung where «using inj by force» closed the clause at once) *)
            fun attempt fs =
              SOME (Timeout.apply (Time.fromSeconds 10) (fn () =>
                Goal.prove ctxt [] [] goal (fn {context = c, ...} =>
                  NO_CONTEXT_TACTIC c (Method.evaluate meth c fs))) ())
              handle ERROR msg => (motivos := msg :: !motivos; NONE)
                   | Timeout.TIMEOUT _ => (motivos := "timeout" :: !motivos; NONE)
            val neg_atoms = map_filter (fn l => if l < 0 then SOME (atom_of (~ l)) else NONE) (nth cls i)
            val schemas = filter (fn s => Thm.concl_of s aconv HOLogic.mk_Trueprop \<^term>\<open>False\<close>
                                          andalso Thm.nprems_of s > 0) facts
            val instances = maps (fn s => schema_instances ctxt s neg_atoms) schemas
            (* schemas that conclude the clause itself (e.g. «p ≤ 5 ⟹ f p = 0 ∨ … ∨ f p = 4»): match the
               conclusion against the clause *)
            val thy = Proof_Context.theory_of ctxt
            val concl_instances = map_filter (fn s =>
              let val (tyenv, tenv) = Pattern.match thy (Thm.concl_of s, goal) (Vartab.empty, Vartab.empty)
                  val insts = map (fn (xi, (T, t)) => ((xi, T), Thm.cterm_of ctxt t)) (Vartab.dest tenv)
              in SOME (Thm.instantiate (TVars.empty, Vars.make insts) s) end
              handle Pattern.MATCH => NONE | THM _ => NONE | TYPE _ => NONE)
              (filter (fn s => not (Thm.concl_of s aconv HOLogic.mk_Trueprop \<^term>\<open>False\<close>)) facts)
            val instances = instances @ concl_instances
            val th =
              (* ground instances FIRST: they close at once, while a general fact alone can make the
                 prover search until the time limit on every one of thousands of clauses (Schur S(4)) *)
              (case get_first attempt (map single instances @ map single facts @ [facts]) of
                SOME th => th
              | NONE => error ("lrat_enc: clause " ^ string_of_int (i + 1) ^ " of the CNF does not follow from "
                               ^ "the problem (" ^ Syntax.string_of_term ctxt goal ^ "), or no prover found it in 5 s; "
                               ^ string_of_int (length facts) ^ " facts; reasons: "
                               ^ space_implode " | " (rev (!motivos)) ^ "; with types: "
                               ^ Syntax.string_of_term (Config.put show_types true ctxt) goal))
          in proved := !proved + 1; cache := Inttab.update (i, th) (!cache); th end)
    val th = replay ctxt atom_table orig (length cls) proof
  in (th, !proved, length cls) end;

val enc_report = Unsynchronized.ref (0, 0);

(* Improvement 3: symmetry transport.  After «rule leaf[where x = π x …]» each subgoal is a clause of the
   target written in another order; it is closed from the ONE premise with the same set of literals (blast on a
   two-formula goal).  Measured: (assumption | blast)+ over ~200 premises ran out of memory, and
   «simp_all only: disj_ac» left 63 subgoals. *)
(* One focus for the whole leaf (clause_perm opened one focus per subgoal, ~460 goals × ~460 premises:
   quadratic, and transport was slower than replaying).  The target's premises go into a table keyed by their
   sorted disjuncts; each premise of the instantiated leaf theorem is looked up and, if its disjuncts are in
   another order, rewritten by the AC-permutation tactic; then OF closes the goal. *)
fun transport_tac ctxt leaf =
  Subgoal.FOCUS (fn {context = c, prems, ...} =>
    let
      val key = map (Syntax.string_of_term c) o sort Term_Ord.fast_term_ord o HOLogic.disjuncts
                o HOLogic.dest_Trueprop
      val tab = fold (fn p => Symtab.update (space_implode "|" (key (Thm.prop_of p)), p)) prems Symtab.empty
      fun supply t =
        (case Symtab.lookup tab (space_implode "|" (key t)) of
          NONE => raise THM ("transport: no premise of the target matches " ^ Syntax.string_of_term c t, 0, [])
        | SOME p =>
            if Thm.prop_of p aconv t then p
            else
              let val eq = Goal.prove c [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (HOLogic.dest_Trueprop
                                                (Thm.prop_of p), HOLogic.dest_Trueprop t)))
                             (fn {context = c', ...} => Conj_Disj_Perm.conj_disj_perm_tac c' 1)
              in @{thm iffD1} OF [eq, p] end)
      val th = leaf OF map supply (Logic.strip_imp_prems (Thm.prop_of leaf))
    in resolve_tac c [th] 1 end) ctxt;

fun clause_perm_tac ctxt =
  Subgoal.FOCUS (fn {context = c, prems, concl, ...} =>
    let
      val key = sort Term_Ord.fast_term_ord o HOLogic.disjuncts o HOLogic.dest_Trueprop
      val k = key (Thm.term_of concl)
    in
      case find_first (fn p => eq_list (op aconv) (key (Thm.prop_of p), k)) prems of
        SOME p =>
          if Thm.prop_of p aconv Thm.term_of concl then resolve_tac c [p] 1   (* same clause, same order *)
          else
          (* «P = D» by the AC-permutation tactic of Isabelle's SMT reconstruction (blast here made
             transport slower than replaying the leaf), then iffD1 *)
          (let
            val eq_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (HOLogic.dest_Trueprop (Thm.prop_of p),
                                                              HOLogic.dest_Trueprop (Thm.term_of concl)))
            val eq = Goal.prove c [] [] eq_goal (fn {context = c', ...} => Conj_Disj_Perm.conj_disj_perm_tac c' 1)
          in resolve_tac c [@{thm iffD1} OF [eq, p]] 1 end
          handle ERROR _ => Method.insert_tac c [p] 1 THEN blast_tac c 1
               | CTERM _ => Method.insert_tac c [p] 1 THEN blast_tac c 1
               | THM _ => Method.insert_tac c [p] 1 THEN blast_tac c 1)
      | NONE => no_tac
    end) ctxt;

fun enc_tac ctxt base meth facts i =
  Subgoal.FOCUS (fn {context = ctxt', prems, ...} =>
    let val (th, used, total) = enc_thm ctxt' base (facts @ prems) meth
    in enc_report := (used, total); resolve_tac ctxt' [th] 1 end) ctxt i;

(* Improvement 6: an EXTERNAL CNF and its LRAT proof as a theorem.  «lrat_import b = "base"» defines
   b_cnf :: (nat ⇒ bool) ⇒ bool as the balanced conjunction of the clauses of base.cnf over the atoms «v i», and
   proves «b: ¬ b_cnf ?v» by forward kernel replay of base.lrat.  The statement is one small proposition: the
   8498 clauses of Lebedev 9×4 as premises of the goal ran out of 8 GiB in lrat_enc.  The only hypothesis
   during the replay is «b_cnf v» (CNF sequent); clause i is reached by log2 m conjunct steps, only when the proof
   uses it.  The reading of DIMACS is checked by a round trip: the clauses are read back FROM THE DEFINED TERM and
   compared with the file's (the meaning of the statement does not rest on read_dimacs alone). *)
(* ablación (Tao, «Math 2.0»: qué piezas hacen falta de verdad): <file>.usadas lista las cláusulas originales
   (índices 0-based < m) que usan las cadenas NECESARIAS de la refutación reconstruida, en rangos «a» o «a-b».  Vale
   para cualquier lrat_import/lrat_cube. *)
(* the original clauses (index < m) used by the chains, distinct and increasing, in ONE pass with a table.
   Before, «distinct (op =) (filter (fn k => k < length cls) (flat chains))»: length of 200 544 clauses for each of
   ~1 M chain entries, plus a quadratic distinct: 94 % of the time of a Keller cube (profile of c1015). *)
fun used_originals m chains =
  Inttab.keys (fold (fold (fn k => if k < m then Inttab.update (k, ()) else I)) chains Inttab.empty);

fun write_used path m chains =
  let
    val idx = used_originals m chains
    fun go a p [] = [(a, p)]
      | go a p (y :: ys) = if y = p + 1 then go a y ys else (a, p) :: go y y ys
    val rs = (case idx of [] => [] | x :: xs => go x x xs)
  in File.write path (cat_lines (map (fn (a, p) => string_of_int a ^
       (if a = p then "" else "-" ^ string_of_int p)) rs) ^ "\n") end;

val import_report = Unsynchronized.ref (0, 0, 0);  (* (clauses used, clauses, resolutions) *)

fun balanced_conj [t] = t
  | balanced_conj ts =
      let val (a, b) = chop (length ts div 2) ts in HOLogic.mk_conj (balanced_conj a, balanced_conj b) end;

fun conj_nth ctxt th m i =
  if m = 1 then th
  else
    let val k = m div 2; val (a, b) = HOLogic.conj_elim th
    in if i < k then conj_nth ctxt a k i else conj_nth ctxt b (m - k) (i - k) end;

fun clauses_of_term m t =
  let
    fun conjs 1 t acc = t :: acc
      | conjs m (Const (\<^const_name>\<open>conj\<close>, _) $ a $ b) acc =
          let val k = m div 2 in conjs k a (conjs (m - k) b acc) end
      | conjs _ _ _ = error "lrat_import: round trip: not a balanced conjunction"
    fun lit (Const (\<^const_name>\<open>Not\<close>, _) $ (Free ("v", _) $ n)) = ~ (HOLogic.dest_number n |> snd)
      | lit (Free ("v", _) $ n) = snd (HOLogic.dest_number n)
      | lit _ = error "lrat_import: round trip: not a literal"
  in map (map lit o HOLogic.disjuncts) (conjs m t []) end;

fun import_cmd (b, base) lthy =
  let
    (* relative to THIS theory's directory (base may be «sub/f»), not the global LRAT_Solver.dir: with
       theories built in parallel a global ref can point at another theory's files *)
    val master = Resources.master_directory (Proof_Context.theory_of lthy)
    val f = fn ext => Path.append master (Path.explode (base ^ ext))
    val text = File.read (f ".cnf")
    val cls = read_dimacs text
    val m = length cls
    val _ = if m = 0 orelse exists null cls then error "lrat_import: empty CNF or empty clause" else ()
    val T = \<^typ>\<open>nat \<Rightarrow> bool\<close>
    val v = Free ("v", T)
    val atom = fn i => v $ HOLogic.mk_number \<^typ>\<open>nat\<close> i
    val lit = fn l => if l > 0 then atom l else HOLogic.mk_not (atom (~ l))
    val body = balanced_conj (map (Library.foldr1 HOLogic.mk_disj o map lit) cls)
    val _ = if clauses_of_term m body = cls then ()
            else error "lrat_import: round trip failed: the defined term is not the CNF of the file"
    val cb = Binding.suffix_name "_cnf" b
    val ((c, (_, def)), lthy1) =
      Local_Theory.define ((cb, NoSyn), ((Thm.def_binding cb, []), Term.lambda v body)) lthy
    val ctxt = lthy1
    val hyp = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (c $ v))
    val unfolded = Conv.fconv_rule (Conv.arg_conv (Conv.fun_conv (Conv.rewr_conv def)
                                                   then_conv Thm.beta_conversion false)) (Thm.assume hyp)
    val atom_table = fold (fn i => Termtab.update (atom i, i))
      (distinct (op =) (maps (map abs) cls)) Termtab.empty
    val used = Unsynchronized.ref 0
    fun orig i = (used := !used + 1; conj_nth ctxt unfolded m i)
    val proof = LRAT_Solver.convert_file cls (f ".lrat")
    val raw = replay ctxt atom_table orig m proof
    (* «notI OF [hyp ⟹ False]» resolved the premise as a new subgoal and gave «(?P ⟹ c v) ⟹ ¬ ?P» *)
    val notI' = Drule.infer_instantiate ctxt [(("P", 0), Thm.cterm_of ctxt (c $ v))] @{thm notI}
    val th = Thm.implies_elim notI' (Thm.implies_intr hyp raw)
    val th = Thm.forall_elim (Thm.cterm_of ctxt (Var (("v", 0), T))) (Thm.forall_intr (Thm.cterm_of ctxt v) th)
    (* counts from the plan (deterministic), not from the global refs counter/used, which theories built in
       parallel share: used = originals in the needed chains, resolutions = Σ (chain length − 1) *)
    val (steps, _) = plan m (#1 proof) (#2 proof)
    val chains = map (fn s => the_default [] (Inttab.lookup (#1 proof) s)) steps
    val n_used = length (used_originals m chains)
    val n_res = fold (fn c => fn acc => acc + length c - 1) chains 0
    val _ = import_report := (n_used, m, n_res)
    (* the report goes next to the .cnf, written here (not by a later ML block reading global refs) *)
    val oracles = Thm_Deps.all_oracles [th]
    val informe = "clauses " ^ string_of_int m ^ "\nsha1_cnf " ^ Message_Digest.rep (SHA1.digest text)
      ^ "\nused " ^ string_of_int n_used ^ "\nresolutions " ^ string_of_int n_res
      ^ "\nderived_steps " ^ string_of_int (length steps) ^ "\noracles " ^ string_of_int (length oracles)
      ^ "\nstatement " ^ XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt (Thm.prop_of th))) ^ "\n"
    val _ = File.write (f ".informe") informe
    val _ = write_used (f ".usadas") m chains
    val _ = writeln ("lrat_import " ^ Binding.print b ^ ":\n" ^ informe)
  in snd (Local_Theory.note ((b, []), [th]) lthy1) end;

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lrat_import\<close>
    "an external CNF (base.cnf) and its LRAT proof (base.lrat) as a theorem «b: ¬ b_cnf ?v», replayed in the kernel"
    (Parse.binding --| \<^keyword>\<open>=\<close> -- Parse.name >> import_cmd);

(* Improvement 7: cubes over ONE shared base.  «lrat_define b = "base"» defines b_cnf once (with the round
   trip) and records its clauses in the theory; «lrat_cube n = "cube" over b» reads cube.cnf, checks that it STARTS
   with exactly the clauses of b, and proves «n: ⟦b_cnf ?v; E1; …; Ek⟧ ⟹ False» from cube.lrat, where E1 … Ek are
   the extra clauses of the cube (its units) as premises.  Measured motive: Keller G7,3 has 21 557 cubes over one
   formula of 200 544 clauses; one definition per cube (lrat_import) would copy that term 21 557 times. *)
structure CNF_Bases = Theory_Data
(
  type T = (int list list * int list) Symtab.table;  (* clauses, variables *)
  val empty = Symtab.empty;
  fun merge (a, b) = Symtab.merge (K true) (a, b);
);

val vT = \<^typ>\<open>nat \<Rightarrow> bool\<close>;
fun atom_v v i = v $ HOLogic.mk_number \<^typ>\<open>nat\<close> i;
fun lit_v v l = if l > 0 then atom_v v l else HOLogic.mk_not (atom_v v (~ l));
fun clause_v v c = Library.foldr1 HOLogic.mk_disj (map (lit_v v) c);

fun define_cmd (b, base) lthy =
  let
    val master = Resources.master_directory (Proof_Context.theory_of lthy)
    val text = File.read (Path.append master (Path.explode (base ^ ".cnf")))
    val cls = read_dimacs text
    val m = length cls
    val _ = if m = 0 orelse exists null cls then error "lrat_define: empty CNF or empty clause" else ()
    val v = Free ("v", vT)
    (* one term per VARIABLE, shared by pointer in every clause (Keller G7,3: 39 424 variables, ~600 000
       literal occurrences; building «v $ numeral» per occurrence took lrat_define close to 8 GiB) — NOT YET MEASURED *)
    val atoms = fold (fn c => fold (fn l => fn t => if Inttab.defined t (abs l) then t
                                                    else Inttab.update (abs l, atom_v v (abs l)) t) c) cls Inttab.empty
    val atom = the o Inttab.lookup atoms
    val lit = fn l => if l > 0 then atom l else HOLogic.mk_not (atom (~ l))
    val body = balanced_conj (map (Library.foldr1 HOLogic.mk_disj o map lit) cls)
    val _ = if clauses_of_term m body = cls then ()
            else error "lrat_define: round trip failed: the defined term is not the CNF of the file"
    val cb = Binding.suffix_name "_cnf" b
    val (_, lthy1) = Local_Theory.define ((cb, NoSyn), ((Thm.def_binding cb, []), Term.lambda v body)) lthy
    val vars = Inttab.keys (fold (fold (fn l => Inttab.update (abs l, ()))) cls Inttab.empty)  (* was quadratic *)
    val _ = writeln ("lrat_define " ^ Binding.print b ^ ": " ^ string_of_int m ^ " clauses, sha1 of the .cnf "
                     ^ Message_Digest.rep (SHA1.digest text))
  in Local_Theory.background_theory (CNF_Bases.map (Symtab.update (Binding.name_of b, (cls, vars)))) lthy1 end;

fun cube_cmd ((n, cube), b) lthy =
  let
    val thy = Proof_Context.theory_of lthy
    val (bcls, bvars) = (case Symtab.lookup (CNF_Bases.get thy) b of SOME x => x
                         | NONE => error ("lrat_cube: no base " ^ quote b ^ " (lrat_define it first)"))
    val m = length bcls
    val master = Resources.master_directory thy
    val f = fn ext => Path.append master (Path.explode (cube ^ ext))
    (* cube.units (only the extra clauses, in DIMACS; the solver saw base ++ units) or a whole cube.cnf
       (21 557 Keller cubes as whole CNFs would be 84 GB of copies of the base) *)
    val (cls, extras) =
      if File.exists (f ".units") then
        let val ex = read_dimacs (File.read (f ".units")) in (bcls @ ex, ex) end
      else
        let val cls = read_dimacs (File.read (f ".cnf"))
            val _ = if length cls >= m andalso take m cls = bcls then ()
                    else error ("lrat_cube: " ^ cube ^ ".cnf does not start with the " ^ string_of_int m
                                ^ " clauses of base " ^ quote b)
        in (cls, drop m cls) end
    val def = Proof_Context.get_thm lthy (b ^ "_cnf_def")
    val c = fst (Logic.dest_equals (Thm.prop_of def))
    val ctxt = lthy
    val v = Free ("v", vT)
    val hyp = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (c $ v))
    (* the replay runs on FREE boolean atoms x_k, not on «v k».  Every resolution unions the hypothesis
       lists of two clause theorems in the kernel, comparing literals: «v (numeral k)» is compared along the binary
       spine of the numeral (16 levels for Keller's 39 424 variables), a Free by its name.  At the end ONE
       instantiation x_k := v k turns the theorem back, and the definition folds the base back into «b_cnf v». *)
    val vars = fold (fn c => fold (insert (op =) o abs) c) extras bvars
    val xs = fold (fn i => Inttab.update (i, Free ("lratx" ^ string_of_int i, HOLogic.boolT))) vars Inttab.empty
    val atom_x = the o Inttab.lookup xs
    fun clause_x cl = Library.foldr1 HOLogic.mk_disj
      (map (fn l => if l > 0 then atom_x l else HOLogic.mk_not (atom_x (~ l))) cl)
    val hyp_x = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (balanced_conj (map clause_x bcls)))
    val unfolded = Thm.assume hyp_x
    (* the extras as ONE hypothesis E1 ∧ … ∧ Ek.  As separate hypotheses, a unit «¬ v 1» is itself a literal:
       the replay indexed it as part of every derived clause and the resolution bookkeeping broke («no literal for
       resolution»; a positive cube had passed by chance).  Split into premises E1 ⟹ … ⟹ Ek at the end. *)
    val k = length extras
    val ex_terms = map clause_x extras
    (* «True ∧ E»: with ONE unit the hypothesis would be a bare literal (x_1), indexed as a literal of every
       clause («no literal for resolution»); the old «v 1» passed the PHP control by chance *)
    val ex_conj = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (HOLogic.mk_conj (\<^term>\<open>True\<close>, balanced_conj ex_terms)))
    val ex_thm = snd (HOLogic.conj_elim (Thm.assume ex_conj))
    fun orig i = if i < m then conj_nth ctxt unfolded m i else conj_nth ctxt ex_thm k (i - m)
    val atom_table = Inttab.fold (fn (i, x) => Termtab.update (x, i)) xs Termtab.empty
    val proof = LRAT_Solver.convert_file cls (f ".lrat")
    val raw = replay ctxt atom_table orig (length cls) proof
    val ex_cts = map (Thm.cterm_of ctxt o HOLogic.mk_Trueprop) ex_terms
    fun conj_intr [th] = th
      | conj_intr ths = let val (a, b) = chop (length ths div 2) ths
                        in @{thm conjI} OF [conj_intr a, conj_intr b] end
    val raw = Thm.implies_elim (Thm.implies_intr ex_conj raw)
                (@{thm conjI} OF [@{thm TrueI}, conj_intr (map Thm.assume ex_cts)])
    val th = raw |> fold_rev Thm.implies_intr ex_cts |> Thm.implies_intr hyp_x
    (* back to v: generalize the x_k and instantiate them all at once with «v k» *)
    val idx = Thm.maxidx_of th + 1
    val names = map (fn (i, _) => "lratx" ^ string_of_int i) (Inttab.dest xs)
    val th = Thm.generalize (Names.empty, Names.make_set names) idx th
    val th = Thm.instantiate (TVars.empty, Vars.make (map (fn (i, _) =>
               ((("lratx" ^ string_of_int i, idx), HOLogic.boolT), Thm.cterm_of ctxt (atom_v v i))) (Inttab.dest xs))) th
    (* the first premise is now exactly the unfolded body of b_cnf v (same balanced shape, same literals) *)
    val eqT = Conv.arg_conv (Conv.fun_conv (Conv.rewr_conv def) then_conv Thm.beta_conversion false) hyp
    val th = Thm.implies_intr hyp (Thm.implies_elim th (Thm.equal_elim eqT (Thm.assume hyp)))
    val th = Thm.forall_elim (Thm.cterm_of ctxt (Var (("v", 0), vT))) (Thm.forall_intr (Thm.cterm_of ctxt v) th)
    val (steps, _) = plan (length cls) (#1 proof) (#2 proof)
    val chains = map (fn s => the_default [] (Inttab.lookup (#1 proof) s)) steps
    val n_used = length (used_originals (length cls) chains)
    val n_res = fold (fn c => fn acc => acc + length c - 1) chains 0
    val oracles = Thm_Deps.all_oracles [th]
    val informe = "base " ^ b ^ " " ^ string_of_int m ^ "\nextra " ^ string_of_int (length extras)
      ^ "\nused " ^ string_of_int n_used ^ "\nresolutions " ^ string_of_int n_res
      ^ "\nderived_steps " ^ string_of_int (length steps) ^ "\noracles " ^ string_of_int (length oracles) ^ "\n"
    val _ = File.write (f ".informe") informe
    val _ = write_used (f ".usadas") m chains
  in snd (Local_Theory.note ((n, []), [th]) lthy) end;

(* «lrat_cover n = "cover" over b cubes "p"»: cover.cnf has clause i = the negation of cube i (cube i is the fact
   p_i, i = 1 … N, from lrat_cube), cover.lrat refutes it.  Each cube theorem ⟦b_cnf v; l1; …; lk⟧ ⟹ False, with
   b_cnf v and the l_j as hypotheses, IS the raw clause ¬l1 ∨ … ∨ ¬lk: the cover refutation is replayed on those,
   and the result is «n: ¬ b_cnf ?v».  No case tree over the cubes: composition costs one replay of the cover. *)
fun cover_cmd ((n, cover), (b, prefix)) lthy =
  let
    val thy = Proof_Context.theory_of lthy
    val (_, bvars) = (case Symtab.lookup (CNF_Bases.get thy) b of SOME x => x
                      | NONE => error ("lrat_cover: no base " ^ quote b))
    val master = Resources.master_directory thy
    val f = fn ext => Path.append master (Path.explode (cover ^ ext))
    val cls = read_dimacs (File.read (f ".cnf"))
    val def = Proof_Context.get_thm lthy (b ^ "_cnf_def")
    val c = fst (Logic.dest_equals (Thm.prop_of def))
    val ctxt = lthy
    val v = Free ("v", vT)
    val cv = Thm.cterm_of ctxt v
    val hyp = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (c $ v))
    val hyp_thm = Thm.assume hyp
    val vars = fold (fn c => fold (insert (op =) o abs) c) cls bvars
    val atom_table = fold (fn i => Termtab.update (atom_v v i, i)) vars Termtab.empty
    fun raw0 i =
      let
        val th = Proof_Context.get_thm ctxt (prefix ^ "_" ^ string_of_int (i + 1))
        val th = Drule.infer_instantiate ctxt [(("v", 0), cv)] th
        val th = Thm.implies_elim th hyp_thm
        val expected = map (fn l => HOLogic.mk_Trueprop (lit_v v (~ l))) (nth cls i)
        val prems = Thm.cprems_of th
        val _ = if eq_set (op aconv) (map Thm.term_of prems, expected) then ()
                else error ("lrat_cover: cube " ^ string_of_int (i + 1) ^ " is not the negation of clause "
                            ^ string_of_int (i + 1) ^ " of " ^ cover ^ ".cnf")
      in fold (fn p => fn t => Thm.implies_elim t (Thm.assume p)) prems th end
    val proof = LRAT_Solver.convert_file cls (f ".lrat")
    val raw = replay_raw ctxt atom_table raw0 (length cls) proof
    val notI' = Drule.infer_instantiate ctxt [(("P", 0), Thm.cterm_of ctxt (c $ v))] @{thm notI}
    val th = Thm.implies_elim notI' (Thm.implies_intr hyp raw)
    val th = Thm.forall_elim (Thm.cterm_of ctxt (Var (("v", 0), vT))) (Thm.forall_intr cv th)
    val oracles = Thm_Deps.all_oracles [th]
    val _ = File.write (f ".informe") ("cubes " ^ string_of_int (length cls) ^ "\noracles "
      ^ string_of_int (length oracles) ^ "\nstatement "
      ^ XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt (Thm.prop_of th))) ^ "\n")
  in snd (Local_Theory.note ((n, []), [th]) lthy) end;

(* Improvement 8: a TRANSFORMATION F -> G as a theorem.  «lrat_link n = "p" over a to b», with a and b bases of
   lrat_define and p.lrat a proof that keeps every clause of G alive at the end, no empty clause (Keller's pairs: PPR
   clauses through ppr2drat).  Conclusion: «n: a_cnf ?v ⟹ ∃w. b_cnf w».  The RAT events change the atoms, so w is not v:
   it is the function that gives each variable its LAST atom.  A list would cost O(i) per lookup, so w = T ∘ num_of_nat
   with T a binary trie over the bits of the numeral (lrat_nd, Num's Bit0/Bit1, least significant first): W (numeral k) = a_k
   costs its bits, with terms shared by pointer.  Nothing here is trusted either: the last atom of a variable that is not
   the one in a clause theorem makes implies_elim fail. *)
fun l_eq_pos W a = \<^instantiate>\<open>W and a in lemma \<open>W \<equiv> a \<Longrightarrow> \<not> W \<Longrightarrow> \<not> a\<close> by simp\<close>
fun l_eq_neg W a = \<^instantiate>\<open>W and a in lemma \<open>W \<equiv> a \<Longrightarrow> W \<Longrightarrow> a\<close> by simp\<close>
fun l_last_pos A = \<^instantiate>\<open>A in lemma \<open>(\<not> A \<Longrightarrow> False) \<Longrightarrow> A\<close> by blast\<close>
fun l_last_neg A = \<^instantiate>\<open>A in lemma \<open>(A \<Longrightarrow> False) \<Longrightarrow> \<not> A\<close> by blast\<close>
fun l_disj_pos A B = \<^instantiate>\<open>A and B in lemma \<open>(\<not> A \<Longrightarrow> B) \<Longrightarrow> A \<or> B\<close> by blast\<close>
fun l_disj_neg A B = \<^instantiate>\<open>A and B in lemma \<open>(A \<Longrightarrow> B) \<Longrightarrow> \<not> A \<or> B\<close> by blast\<close>

datatype trie = Tleaf of cterm | Tnode of cterm * cterm * trie * trie;  (* the node, its value at One, Bit0 and Bit1 *)

fun trie_ct (Tleaf c) = c
  | trie_ct (Tnode (c, _, _, _)) = c;

fun trie_build [] = Tleaf \<^cterm>\<open>lrat_lf\<close>
  | trie_build ks =
      let
        val a = (case find_first (fn (r, _) => r = 1) ks of SOME (_, c) => c | NONE => \<^cterm>\<open>False\<close>)
        val f = trie_build (map_filter (fn (r, c) => if r mod 2 = 0 then SOME (r div 2, c) else NONE) ks)
        val g = trie_build (map_filter (fn (r, c) => if r mod 2 = 1 andalso r > 1 then SOME (r div 2, c) else NONE) ks)
        val c = Thm.apply (Thm.apply (Thm.apply \<^cterm>\<open>lrat_nd\<close> a) (trie_ct f)) (trie_ct g)
      in Tnode (c, a, f, g) end;

val numfunT = \<^typ>\<open>num \<Rightarrow> bool\<close>;
fun inst_nd th a f g m =
  Thm.instantiate (TVars.empty, Vars.make
    ([((("a", 0), HOLogic.boolT), a), ((("f", 0), numfunT), f), ((("g", 0), numfunT), g)]
     @ (case m of SOME c => [((("m", 0), \<^typ>\<open>num\<close>), c)] | NONE => []))) th;

(* (the num r as a cterm, ⊢ node r = value) *)
fun trie_eval (Tnode (_, a, f, g)) r =
      if r = 1 then (\<^cterm>\<open>num.One\<close>, inst_nd @{thm lrat_nd_One} a (trie_ct f) (trie_ct g) NONE)
      else
        let
          val even = r mod 2 = 0
          val (mct, th) = trie_eval (if even then f else g) (r div 2)
          val rule = inst_nd (if even then @{thm lrat_nd_Bit0} else @{thm lrat_nd_Bit1}) a (trie_ct f) (trie_ct g) (SOME mct)
        in (Thm.apply (if even then \<^cterm>\<open>num.Bit0\<close> else \<^cterm>\<open>num.Bit1\<close>) mct, Thm.transitive rule th) end
  | trie_eval (Tleaf _) r = raise THM ("trie_eval: no value at " ^ string_of_int r, 0, []);

(* «lrat_extend s = b "file"»: s_cnf v ≡ b_cnf v ∧ E1 ∧ … with the extra clauses of file.units.  A chain of formulas
   that only grow (Keller's 149: one base, 205 clauses more) needs ONE big definition: a definition per formula would
   put 149 copies of 200 000 clauses in the theory. *)
structure CNF_Exts = Theory_Data
(
  type T = (string * int list list) Symtab.table;  (* the plain base, the extra clauses *)
  val empty = Symtab.empty;
  fun merge (a, b) = Symtab.merge (K true) (a, b);
);

fun parts thy x =   (* (clauses of the plain base, extra clauses, variables) *)
  let
    val (b, ex) = the_default (x, []) (Symtab.lookup (CNF_Exts.get thy) x)
    val (cls, vars) = (case Symtab.lookup (CNF_Bases.get thy) b of SOME y => y
                       | NONE => error ("no base " ^ quote b))
  in (cls, ex, fold (fold (insert (op =) o abs)) ex vars) end;

fun body_of (c0, ex) mk =
  if null ex then balanced_conj (map mk c0)
  else HOLogic.mk_conj (balanced_conj (map mk c0), balanced_conj (map mk ex));

fun leaves_of (c0, ex) th =
  if null ex then RAT_Events.conj_leaves (length c0) th
  else
    let val (a, b) = HOLogic.conj_elim th
    in RAT_Events.conj_leaves (length c0) a @ RAT_Events.conj_leaves (length ex) b end;

fun intro_of (c0, ex) ths =
  if null ex then RAT_Events.conj_intro ths
  else
    let
      val (a, b) = chop (length c0) ths
      val (ta, tb) = (RAT_Events.conj_intro a, RAT_Events.conj_intro b)
    in Thm.implies_elim (Thm.implies_elim (RAT_Events.l_conjI (RAT_Events.judg ta) (RAT_Events.judg tb)) ta) tb end;

fun unfold_conv lthy x =
  let
    val def = Proof_Context.get_thm lthy (x ^ "_cnf_def")
    val step = Conv.fun_conv (Conv.rewr_conv def) then_conv Thm.beta_conversion false
  in
    (case Symtab.lookup (CNF_Exts.get (Proof_Context.theory_of lthy)) x of
      NONE => step
    | SOME (b, _) => step then_conv Conv.fun_conv (Conv.arg_conv (unfold_conv lthy b)))
  end;

fun extend_cmd (s, (b, file)) lthy =
  let
    val thy = Proof_Context.theory_of lthy
    val _ = if Symtab.defined (CNF_Bases.get thy) b then () else error ("lrat_extend: no plain base " ^ quote b)
    val ex = read_dimacs (File.read (Path.append (Resources.master_directory thy) (Path.explode (file ^ ".units"))))
    val k = length ex
    val _ = if k = 0 orelse exists null ex then error "lrat_extend: no extra clauses, or an empty one" else ()
    val v = Free ("v", vT)
    val ebody = balanced_conj (map (clause_v v) ex)
    val _ = if clauses_of_term k ebody = ex then ()
            else error "lrat_extend: round trip failed: the defined term is not the file"
    val c = fst (Logic.dest_equals (Thm.prop_of (Proof_Context.get_thm lthy (b ^ "_cnf_def"))))
    val cb = Binding.suffix_name "_cnf" s
    val (_, lthy1) = Local_Theory.define ((cb, NoSyn),
      ((Thm.def_binding cb, []), Term.lambda v (HOLogic.mk_conj (c $ v, ebody)))) lthy
  in Local_Theory.background_theory (CNF_Exts.map (Symtab.update (Binding.name_of s, (b, ex)))) lthy1 end;

fun link_cmd ((n, prf), (a, b)) lthy =
  let
    val thy = Proof_Context.theory_of lthy
    val (a0, aex, avars) = parts thy a
    val (b0, bex, bvars) = parts thy b
    val acls = a0 @ aex
    val bcls = b0 @ bex
    val m = length acls
    val master = Resources.master_directory thy
    val f = fn ext => Path.append master (Path.explode (prf ^ ext))
    val ca = fst (Logic.dest_equals (Thm.prop_of (Proof_Context.get_thm lthy (a ^ "_cnf_def"))))
    val cb = fst (Logic.dest_equals (Thm.prop_of (Proof_Context.get_thm lthy (b ^ "_cnf_def"))))
    val ctxt = lthy
    val v = Free ("v", vT)
    val hyp = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (ca $ v))
    val vars = fold (insert (op =)) bvars avars
    val xs = fold (fn i => Inttab.update (i, Free ("lratx" ^ string_of_int i, HOLogic.boolT))) vars Inttab.empty
    val atom_x = the o Inttab.lookup xs
    fun clause_x cl = Library.foldr1 HOLogic.mk_disj
      (map (fn l => if l > 0 then atom_x l else HOLogic.mk_not (atom_x (~ l))) cl)
    val hyp_x = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (body_of (a0, aex) clause_x))
    val leaves = Array.fromList (leaves_of (a0, aex) (Thm.assume hyp_x))
    val atom_table = Inttab.fold (fn (i, x) => Termtab.update (x, i)) xs Termtab.empty
    val (tab, empty, events, alive) = LRAT_Solver.convert_gen true acls (LRAT_Solver.iter_file (f ".lrat"))
    (* every clause of G must be alive at the end of the proof *)
    fun key c = space_implode " " (map string_of_int (sort int_ord c))
    val alive_tab = fold (fn (c, s) => Symtab.update (key c, s)) alive Symtab.empty
    val sids = map_index (fn (j, c) =>
      (case Symtab.lookup alive_tab (key c) of
        SOME s => s
      | NONE => error ("lrat_link: clause " ^ string_of_int (j + 1) ^ " of " ^ b ^ " is not alive at the end of the proof")))
      bcls
    val finals = distinct (op =) (sort int_ord sids)
    fun finish get atom_now =
      let
        val atom_ct = Thm.cterm_of ctxt o the o atom_now
        val T = trie_build (map (fn k => (k, atom_ct k)) bvars)
        val Tct = trie_ct T
        val inst_T = fn th => fn extra =>
          Thm.instantiate (TVars.empty, Vars.make (((("T", 0), numfunT), Tct) :: extra)) th
        val W1 = inst_T @{thm lrat_W1} []
        val Wct = Thm.dest_fun (Thm.lhs_of W1)
        fun eq_of k =
          let val (mct, th) = trie_eval T k
          in Thm.transitive (if k = 1 then W1 else inst_T @{thm lrat_W} [((("k", 0), \<^typ>\<open>num\<close>), mct)]) th end
        val eqs = Unsynchronized.ref (Inttab.empty : thm Inttab.table)
        fun eq k =
          (case Inttab.lookup (!eqs) k of SOME th => th
           | NONE => let val th = eq_of k in eqs := Inttab.update (k, th) (!eqs); th end)
        fun Wk k = Thm.lhs_of (eq k)
        fun ak k = Thm.rhs_of (eq k)
        val cprop_of_ct = Thm.apply \<^cterm>\<open>Trueprop\<close>
        (* [the hypothesis of literal l in W] ⊢ the hypothesis of l in the last atoms *)
        val lits = Unsynchronized.ref (Inttab.empty : (cterm * thm) Inttab.table)
        fun lit_thm l =
          (case Inttab.lookup (!lits) l of SOME x => x
           | NONE =>
               let
                 val k = abs l
                 val (W, x) = (Wk k, ak k)
                 val h = cprop_of_ct (if l > 0 then Thm.apply \<^cterm>\<open>Not\<close> W else W)
                 val r = Thm.implies_elim (Thm.implies_elim ((if l > 0 then l_eq_pos else l_eq_neg) W x) (eq k)) (Thm.assume h)
                 val y = (h, r)
               in lits := Inttab.update (l, y) (!lits); y end)
        fun disj_of cl s =
          let
            val (th, hs) = get s
            val th1 = fold (fn (idx, ch) => fn t =>
                Thm.implies_elim (Thm.implies_intr ch t) (snd (lit_thm (~ idx)))) hs th
            fun lit_prem t l = Thm.implies_intr (fst (lit_thm l)) t
            val (l0, rest) = (case rev cl of x :: y => (x, y) | [] => error "lrat_link: empty clause")
            val t0 = Thm.implies_elim ((if l0 > 0 then l_last_pos else l_last_neg) (Wk (abs l0))) (lit_prem th1 l0)
          in
            fold (fn l => fn t =>
              Thm.implies_elim ((if l > 0 then l_disj_pos else l_disj_neg) (Wk (abs l)) (RAT_Events.judg t)) (lit_prem t l))
              rest t0
          end
        val body = intro_of (b0, bex) (map2 disj_of bcls sids)
        val goal = Thm.apply (Thm.cterm_of ctxt cb) Wct
        val eqT = unfold_conv lthy b goal
        val cbW = Thm.equal_elim (Thm.symmetric (Thm.combination (Thm.reflexive \<^cterm>\<open>Trueprop\<close>) eqT)) body
        val ex = Drule.infer_instantiate ctxt [(("P", 0), Thm.cterm_of ctxt cb), (("x", 0), Wct)] @{thm exI}
      in Thm.implies_elim ex cbW end
    val raw = replay_open ctxt atom_table (fn i => CNF.clause2raw_thm ctxt (Array.sub (leaves, i))) m
      (tab, empty, events) finals finish
    (* back to v, as in lrat_cube *)
    val th = Thm.implies_intr hyp_x raw
    val idx = Thm.maxidx_of th + 1
    val names = map (fn (i, _) => "lratx" ^ string_of_int i) (Inttab.dest xs)
    val th = Thm.generalize (Names.empty, Names.make_set names) idx th
    val th = Thm.instantiate (TVars.empty, Vars.make (map (fn (i, _) =>
               ((("lratx" ^ string_of_int i, idx), HOLogic.boolT), Thm.cterm_of ctxt (atom_v v i))) (Inttab.dest xs))) th
    val eqT = Conv.arg_conv (unfold_conv lthy a) hyp
    val th = Thm.implies_intr hyp (Thm.implies_elim th (Thm.equal_elim eqT (Thm.assume hyp)))
    val th = Thm.forall_elim (Thm.cterm_of ctxt (Var (("v", 0), vT))) (Thm.forall_intr (Thm.cterm_of ctxt v) th)
    val oracles = Thm_Deps.all_oracles [th]
    val (ne, npos, nneg, ntaut) = !RAT_Events.report
    val informe = "from " ^ a ^ " " ^ string_of_int m ^ "\nto " ^ b ^ " " ^ string_of_int (length bcls)
      ^ "\nevents " ^ string_of_int (length events) ^ "\nreplayed " ^ string_of_int ne
      ^ "\ntransports " ^ string_of_int npos ^ " " ^ string_of_int nneg ^ " " ^ string_of_int ntaut
      ^ "\nchains " ^ string_of_int (Inttab.size tab) ^ "\noracles " ^ string_of_int (length oracles)
      ^ "\nstatement " ^ XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt (Thm.prop_of th))) ^ "\n"
    val _ = File.write (f ".informe") informe
    val _ = writeln ("lrat_link " ^ Binding.print n ^ ":\n" ^ informe)
  in snd (Local_Theory.note ((n, []), [th]) lthy) end;

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lrat_link\<close>
    "a transformation proof between two defined bases: «n: a_cnf ?v ⟹ ∃w. b_cnf w»"
    (Parse.binding --| \<^keyword>\<open>=\<close> -- Parse.name --| \<^keyword>\<open>over\<close> -- Parse.name
      --| \<^keyword>\<open>to\<close> -- Parse.name >> (fn (((n, p), a), b) => link_cmd ((n, p), (a, b))));

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lrat_extend\<close>
    "a formula that extends a plain base: s_cnf v ≡ b_cnf v ∧ the extra clauses of file.units"
    (Parse.binding --| \<^keyword>\<open>=\<close> -- Parse.name -- Parse.name >> (fn ((s, b), f) => extend_cmd (s, (b, f))));

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lrat_cover\<close>
    "compose cube theorems p_1 … p_N with a refutation of the negated cubes: «n: ¬ b_cnf ?v»"
    (Parse.binding --| \<^keyword>\<open>=\<close> -- Parse.name --| \<^keyword>\<open>over\<close> -- Parse.name
      --| \<^keyword>\<open>cubes\<close> -- Parse.name >> (fn (((n, c), b), p) => cover_cmd ((n, c), (b, p))));

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lrat_define\<close>
    "define b_cnf :: (nat ⇒ bool) ⇒ bool from base.cnf (round trip checked) as a base for lrat_cube"
    (Parse.binding --| \<^keyword>\<open>=\<close> -- Parse.name >> define_cmd);

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lrat_cube\<close>
    "a cube over a defined base: cube.cnf = base clauses + extra clauses; theorem «⟦b_cnf ?v; extras⟧ ⟹ False»"
    (Parse.binding --| \<^keyword>\<open>=\<close> -- Parse.name --| \<^keyword>\<open>over\<close> -- Parse.name >> cube_cmd);

end;
