(*  Title:      lrat_solver.ML
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Reading of LRAT proofs and their conversion into resolution chains.
*)

(*  LRAT proofs replayed by Isabelle's kernel through HOL/Tools/sat.ML.

    The solver "lrat" receives the CNF that sat.ML builds from the goal, writes it in DIMACS form and
    looks for a precomputed LRAT proof named after the SHA1 digest of that DIMACS text, in the
    directory LRAT_Solver.dir.  If there is none, it writes the .cnf file and fails, so that an
    external solver (CaDiCaL) can produce the proof.  Otherwise every RUP step of the LRAT proof is
    turned into a trivial resolution chain (conflict clause first, then the used unit clauses
    backwards) in the format of SAT_Solver.proof.  The kernel replays the chain in sat.ML; nothing
    here is trusted: a wrong conversion makes the replay fail, it cannot produce a theorem.
*)

structure LRAT_Solver =
struct

val dir = Unsynchronized.ref Path.current;

fun clauses_of fm =
  let
    fun lits (Prop_Logic.Or (a, b)) acc = lits a (lits b acc)
      | lits (Prop_Logic.BoolVar i) acc = i :: acc
      | lits (Prop_Logic.Not (Prop_Logic.BoolVar i)) acc = ~ i :: acc
      | lits _ _ = error "LRAT_Solver: formula is not in CNF"
    fun cls (Prop_Logic.And (a, b)) acc = cls a (cls b acc)
      | cls c acc = lits c [] :: acc
  in cls fm [] end;

fun int_str i = if i < 0 then "-" ^ string_of_int (~ i) else string_of_int i;

fun dimacs cls =
  let
    val n = fold (fn c => fold (fn l => Integer.max (abs l)) c) cls 0
    val body = map (fn c => space_implode " " (map int_str c @ ["0"]) ^ "\n") cls
  in String.concat (("p cnf " ^ string_of_int n ^ " " ^ string_of_int (length cls) ^ "\n") :: body) end;

fun to_int s =
  (case Int.fromString s of
    SOME i => i
  | NONE => error ("LRAT_Solver: number expected, found " ^ quote s));

(* split a token list at the first "0" *)
fun upto_zero (t :: ts) acc =
      if t = 0 then (rev acc, ts) else upto_zero ts (t :: acc)
  | upto_zero [] _ = error "LRAT_Solver: missing terminating 0";

exception DONE of int;

(* lines of a file in blocks of 1 MB (File.read of a 444 MB certificate raised Size: one ML string) *)
fun iter_lines path f =
  File_Stream.open_input (fn ins =>
    let
      fun loop rest =
        (case File_Stream.input_size 1048576 ins of
          "" => if rest = "" then () else f rest
        | chunk =>
            let val parts = String.fields (fn ch => ch = #"\n") (rest ^ chunk)
            in List.app f (fst (split_last parts)); loop (List.last parts) end)
    in loop "" end) path;

(* RAT steps.  A line «i p A 0 h… -k g… -k' g'… 0» adds C = p ∨ A by RAT on its first literal p.  It
   becomes an EVENT for the replay: a fresh atom X with X = (P ∨ ¬A) (sign as in lrat_replay.ML) replaces the atom
   of var p, and every clause of var p that is used later is transported.  For each group (opponent k with ¬p) the
   resolvent R = C ∪ (D_k \ {¬p}) is derived here as a RUP pseudo-step from the shared hints and the group hints,
   with D_k the clause the LRAT DECLARES (the hints were computed for it).  occ lists, at the time of the event,
   every clause of var p with its current literals and how it is transported:
     OPos               the clause contains p             (lemma «cláusula con p»)
     ONeg r             it contains ¬p; resolvent sid r   (lemma «cláusula con ¬p»)
     OTaut a            it contains ¬p, and ¬a with a ∈ A: C ∪ (D \ ¬p) is a tautology, no resolvent needed
                        (if ¬a is only in the declared clause, the replay adds it: the transported clause gets ¬a)
     OMissing           it contains ¬p and nothing justifies it: the replay fails if it is still needed.
   Kernel safety does not depend on any of this: a wrong event makes an inference fail. *)
datatype occ_kind = OPos | ONeg of int | OTaut of int | OMissing;
type rat_event = {sid : int, pivot : int, rest : int list, occ : (int * occ_kind) list};

fun convert cls text = convert_with cls (fn f => List.app f (split_lines text))
and convert_with cls iter =
  (case convert_full cls iter of
    (tab, e, []) => (tab, e)
  | _ => error "LRAT_Solver: this proof has RAT steps; use the replay of lrat_replay.ML (convert_full)")
and convert_full cls iter = (fn (tab, e, ev, _) => (tab, e, ev)) (convert_gen false cls iter)
(* open = true for a TRANSFORMATION F -> G (no empty clause): the proof may just end, and the last component lists
   the clauses alive at the end as (sorted declared literals, sid).  Then e is the last sid. *)
and convert_gen opened cls iter =
  let
    val n = length cls
    (* arrays instead of functional tables.  Clause records indexed by LRAT id (growing arrays); the
       assignment of the forward pass and the literal set of the backward pass are «stamped» arrays indexed by
       literal (2v or 2v+1), so nothing is cleared between steps.  Same chains as before. *)
    val maxv = Unsynchronized.ref (fold (fn c => fold (fn l => fn m => Int.max (m, abs l)) c) cls 1)
    val lits = Unsynchronized.ref (Array.array (2 * n + 16, NONE : int list option))
    val sid = Unsynchronized.ref (Array.array (2 * n + 16, ~1))
    fun grow i =
      if i < Array.length (!lits) then ()
      else
        let
          val cap = Int.max (i + 1, 2 * Array.length (!lits))
          val l2 = Array.array (cap, NONE) and s2 = Array.array (cap, ~1)
        in
          Array.copy {src = !lits, dst = l2, di = 0}; Array.copy {src = !sid, dst = s2, di = 0};
          lits := l2; sid := s2
        end
    val _ = List.app (fn (k, c) => (grow (k + 1); Array.update (!lits, k + 1, SOME c); Array.update (!sid, k + 1, k)))
      (map_index I cls)
    val next = Unsynchronized.ref n
    val tab = Unsynchronized.ref (Inttab.empty : int list Inttab.table)
    fun lits_of h =
      (case (if h < Array.length (!lits) then Array.sub (!lits, h) else NONE) of
        SOME c => c
      | NONE => error ("LRAT_Solver: hint " ^ string_of_int h ^ " refers to an unknown clause"))
    fun sid_of h = Array.sub (!sid, h)
    fun ix l = if l > 0 then 2 * l else 2 * (~ l) + 1
    val asg = Unsynchronized.ref (Array.array (2 * !maxv + 2, 0))   (* asg[ix l] = stamp: l is assigned true *)
    val acc = Unsynchronized.ref (Array.array (2 * !maxv + 2, 0))   (* acc[ix l] = stamp: l is in the resolvent *)
    fun fit v =
      if 2 * v + 1 < Array.length (!asg) then ()
      else
        let val cap = 2 * (2 * v + 2)
            val a2 = Array.array (cap, 0) and c2 = Array.array (cap, 0)
        in Array.copy {src = !asg, dst = a2, di = 0}; Array.copy {src = !acc, dst = c2, di = 0}; asg := a2; acc := c2 end
    val stamp = Unsynchronized.ref 0
    (* RUP derivation of (a subset of) clause c from hints hs: SOME (chain of LRAT ids, proved literals), or NONE
       if the hints end without a conflict *)
    fun derive i c hs =
      let
        val _ = Unsynchronized.inc stamp
        val st = !stamp
        val _ = List.app (fn l => (fit (abs l); Array.update (!asg, ix (~ l), st))) c
        fun true_now l = Array.sub (!asg, ix l) = st
        fun fwd [] _ = NONE
          | fwd (h :: rest) recs =
              (case filter (fn l => (fit (abs l); not (true_now (~ l)))) (lits_of h) of
                [] => SOME (h, recs)
              | [u] => (Array.update (!asg, ix u, st); fwd rest ((h, u) :: recs))
              | _ => error ("LRAT_Solver: hint " ^ string_of_int h ^ " is not unit in step " ^ string_of_int i))
      in
        (case fwd hs [] of
          NONE => NONE
        | SOME (conf, recs) =>
            let
              val cand = Unsynchronized.ref ([] : int list)   (* literals ever added to the resolvent *)
              fun ins l = if Array.sub (!acc, ix l) = st then () else (Array.update (!acc, ix l, st); cand := l :: !cand)
              val _ = List.app ins (lits_of conf)
              fun bwd [] ch = rev ch
                | bwd ((h, u) :: rs) ch =
                    if Array.sub (!acc, ix (~ u)) = st then
                      (Array.update (!acc, ix (~ u), 0); List.app (fn l => if l <> u then ins l else ()) (lits_of h);
                       bwd rs (h :: ch))
                    else bwd rs ch
              val chain = bwd recs [conf]
              val d = sort int_ord (filter (fn l => Array.sub (!acc, ix l) = st) (distinct (op =) (!cand)))
            in SOME (chain, d) end)
      end
    (* declared literals of derived clauses, kept only where they differ from the proved ones (RAT groups need them) *)
    val decl = Unsynchronized.ref (Inttab.empty : int list Inttab.table)
    fun decl_of k = the_default (lits_of k) (Inttab.lookup (!decl) k)
    (* occurrence index var -> LRAT ids, built at the first RAT step and kept up to date afterwards *)
    val occ_ix = Unsynchronized.ref (NONE : int list Inttab.table option)
    (* LRAT deletions.  A deleted clause is no opponent and is never cited again, so it is not transported
      .  Ignoring them cost hole20 125 M occurrences instead of 224 k. *)
    val dead = Unsynchronized.ref (Inttab.empty : unit Inttab.table)
    fun kill k = dead := Inttab.update (k, ()) (!dead)
    fun occ_add k c =
      (case !occ_ix of
        NONE => ()
      | SOME t => occ_ix := SOME (fold (fn l => Inttab.map_default (abs l, []) (cons k)) c t))
    fun occ_build () =
      if is_some (!occ_ix) then ()
      else
        (occ_ix := SOME Inttab.empty;
         Array.appi (fn (k, SOME c) => occ_add k c | _ => ()) (!lits))
    val events = Unsynchronized.ref ([] : rat_event list)
    fun store i s c d =
      (grow i; Array.update (!sid, i, s); Array.update (!lits, i, SOME d);
       if length d <> length c then decl := Inttab.update (i, c) (!decl) else ();
       occ_add i d)
    fun add_rup i c hs =
      (case derive i c hs of
        NONE => error ("LRAT_Solver: step " ^ string_of_int i ^ " ends without a conflict")
      | SOME (chain, d) =>
          let val s = !next in
            next := s + 1;
            tab := Inttab.update (s, map sid_of chain) (!tab);
            store i s c d;
            if null d then raise DONE s else ()
          end)
    fun groups_of [] = []
      | groups_of (k :: rest) =
          let val (g, rest') = chop_prefix (fn h => h > 0) rest
          in (~ k, g) :: groups_of rest' end
    fun add_rat i c shared grs =
      (case derive i c shared of
        SOME _ => add_rup i c shared       (* RUP already: no event *)
      | NONE =>
          let
            val p = (case c of p :: _ => p | [] => error ("LRAT_Solver: empty RAT clause in step " ^ string_of_int i))
            val u = abs p
            val rest = tl c
            val _ = occ_build ()
            val gtab = fold (fn (k, g) => Inttab.update (k, g)) grs Inttab.empty
            fun taut_with lits = find_first (fn a => member (op =) lits (~ a)) rest
            val ids = filter_out (Inttab.defined (!dead))
              (sort_distinct int_ord (the_default [] (Inttab.lookup (the (!occ_ix)) u)))
            val _ = occ_ix := SOME (Inttab.update (u, ids) (the (!occ_ix)))
            fun one k =
              let val lk = lits_of k in
                if member (op =) lk p then SOME (sid_of k, OPos)
                else if not (member (op =) lk (~ p)) then NONE      (* var u left this clause (cannot happen) *)
                else
                  (case taut_with lk of
                    SOME a => SOME (sid_of k, OTaut a)
                  | NONE =>
                      (case Inttab.lookup gtab k of
                        SOME g =>
                          let
                            val dk = decl_of k
                            val kc = distinct (op =) (c @ filter (fn l => l <> ~ p) dk)
                          in
                            (case taut_with dk of
                              SOME a =>                                        (* declared clause has ¬a *)
                                (Array.update (!lits, k, SOME (sort int_ord (distinct (op =) (~ a :: lk))));
                                 occ_add k [~ a]; SOME (sid_of k, OTaut a))
                            | NONE =>
                                (case derive i kc (shared @ g) of
                                  NONE => error ("LRAT_Solver: RAT group " ^ string_of_int k ^ " of step " ^
                                                 string_of_int i ^ " ends without a conflict")
                                | SOME (chain, dr) =>
                                    let
                                      val r = !next
                                      val _ = next := r + 1
                                      val _ = tab := Inttab.update (r, map sid_of chain) (!tab)
                                      val add_l = filter (fn l => l <> p andalso not (member (op =) rest l)) dr
                                      val nl = sort int_ord (distinct (op =) (lk @ add_l))
                                    in
                                      Array.update (!lits, k, SOME nl); occ_add k add_l; SOME (sid_of k, ONeg r)
                                    end))
                          end
                      | NONE =>
                          (case taut_with (decl_of k) of
                            SOME a =>
                              (Array.update (!lits, k, SOME (sort int_ord (distinct (op =) (~ a :: lk))));
                               occ_add k [~ a]; SOME (sid_of k, OTaut a))
                          | NONE =>
                              (* an opponent may be closed by the shared hints alone (no group) *)
                              let val kc = distinct (op =) (c @ filter (fn l => l <> ~ p) (decl_of k)) in
                                (case derive i kc shared of
                                  NONE => SOME (sid_of k, OMissing)
                                | SOME (chain, dr) =>
                                    let
                                      val r = !next
                                      val _ = next := r + 1
                                      val _ = tab := Inttab.update (r, map sid_of chain) (!tab)
                                      val add_l = filter (fn l => l <> p andalso not (member (op =) rest l)) dr
                                      val nl = sort int_ord (distinct (op =) (lk @ add_l))
                                    in
                                      Array.update (!lits, k, SOME nl); occ_add k add_l; SOME (sid_of k, ONeg r)
                                    end)
                              end)))
              end
            val occ = map_filter one ids
            val s = !next
          in
            next := s + 1;
            events := {sid = s, pivot = p, rest = rest, occ = occ} :: !events;
            store i s c c
          end)
    (* a line with positive hints only is RUP, or RAT without opponents (e.g. an extension variable):
       add_rat tries RUP first *)
    fun add i c hs =
      if null c then add_rup i c hs
      else
        let val (shared, negs) = chop_prefix (fn h => h > 0) hs
        in add_rat i c shared (groups_of negs) end
    fun line l =
      (case String.tokens Char.isSpace l of
        [] => ()
      | "c" :: _ => ()
      | _ :: "d" :: ks => List.app (kill o to_int) ks
      | t :: ts =>
          let
            val (c, rest) = upto_zero (map to_int ts) []
            val (hs, _) = upto_zero rest []
          in add (to_int t) c hs end)
    fun alive () =
      fold (fn k => fn acc =>
          (case (if k < Array.length (!lits) then Array.sub (!lits, k) else NONE) of
            NONE => acc
          | SOME _ => if Inttab.defined (!dead) k then acc else (sort int_ord (decl_of k), sid_of k) :: acc))
        (1 upto Array.length (!lits) - 1) []
  in
    (iter line;
     if opened then (!tab, !next - 1, rev (!events), alive ())
     else error "LRAT_Solver: the proof never derives the empty clause")
    handle DONE e => (!tab, e, rev (!events), [])
  end;

(* lines of an XZ-compressed proof (<file>.xz), uncompressed in memory by Isabelle's XZ (AFP: 7.5 MB instead of 35) *)
fun iter_lines_xz path f =
  let
    fun loop rest [] = if rest = "" then () else f rest
      | loop rest (chunk :: chunks) =
          let val parts = String.fields (fn ch => ch = #"\n") (rest ^ chunk)
          in List.app f (fst (split_last parts)); loop (List.last parts) chunks end
  in loop "" (Bytes.contents (XZ.uncompress (Bytes.read path))) end;

fun xz_of path = Path.ext "xz" path;
fun proof_exists path = File.exists path orelse File.exists (xz_of path);

fun iter_file path = if File.exists path then iter_lines path else iter_lines_xz (xz_of path);

(* (chains, empty clause, RAT events) *)
fun convert_file cls path = convert_full cls (iter_file path);

fun solver fm =
  let
    val cls = clauses_of fm
    val text = dimacs cls
    val base = "lrat_" ^ Message_Digest.rep (SHA1.digest text)
    val cnf = Path.append (!dir) (Path.basic (base ^ ".cnf"))
    val prf = Path.append (!dir) (Path.basic (base ^ ".lrat"))
  in
    if File.exists prf then SAT_Solver.UNSATISFIABLE (SOME (convert_with cls (iter_file prf)))
    else
      (File.write cnf text;
       error ("LRAT_Solver: no proof for this formula; wrote " ^ Path.print cnf ^
         " (run an LRAT-producing solver on it, save the proof as " ^ base ^ ".lrat, rebuild)"))
  end;

val _ = SAT_Solver.add_solver ("lrat", solver);

end;
