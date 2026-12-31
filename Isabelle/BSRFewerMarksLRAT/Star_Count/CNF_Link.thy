(*  Title:      CNF_Link.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   From the truth of a list of clauses to the formula that lrat_import defines from a file.
*)

section \<open>Lists of clauses and the formula of a file\<close>

theory CNF_Link
  imports LRAT_Bridge.LRAT_Kernel
  keywords "cnf_literal" :: thy_decl
begin

paragraph \<open>Idea.\<close>

text \<open>A formula is a list of lists of integers, as in a DIMACS file. The command \<open>cnf_literal\<close> reads the file into such
  a list, and the method \<open>cnf_link\<close> takes the clauses out of the list one by one and rebuilds the conjunction of
  \<open>lrat_import\<close>. If a clause, a literal or the order differs, the last resolution fails.\<close>

paragraph \<open>Scope.\<close>

text \<open>Literals are nonzero integers; the variable \<open>n\<close> is the value of the valuation at the natural number \<open>n\<close>.\<close>

paragraph \<open>Open.\<close>

text \<open>Could \<open>lrat_import\<close> state its theorem on the list of clauses directly, so that no link is needed?\<close>

definition lit_true :: "(nat \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> bool" where
  "lit_true v l = (if 0 < l then v (nat l) else \<not> v (nat (- l)))"

definition clause_true :: "(nat \<Rightarrow> bool) \<Rightarrow> int list \<Rightarrow> bool" where
  "clause_true v C = (\<exists>l\<in>set C. lit_true v l)"

definition formula_true :: "(nat \<Rightarrow> bool) \<Rightarrow> int list list \<Rightarrow> bool" where
  "formula_true v F = (\<forall>C\<in>set F. clause_true v C)"

lemma lit_true_pos: "0 < n \<Longrightarrow> lit_true v (int n) = v n"
  by (simp add: lit_true_def)

lemma lit_true_neg: "lit_true v (- int n) = (\<not> v n)"
  by (simp add: lit_true_def)

lemma formula_true_append: "formula_true v (F @ G) \<longleftrightarrow> formula_true v F \<and> formula_true v G"
  unfolding formula_true_def by auto

lemma formula_true_ConsD: "formula_true v (C # F) \<Longrightarrow> clause_true v C \<and> formula_true v F"
  unfolding formula_true_def by simp

lemma formula_true_appendD: "formula_true v (F @ G) \<Longrightarrow> formula_true v F \<and> formula_true v G"
  by (simp add: formula_true_append)

lemma clause_true_one: "clause_true v [l] = lit_true v l"
  by (simp add: clause_true_def)

lemma clause_true_two: "clause_true v (l # l' # ls) = (lit_true v l \<or> clause_true v (l' # ls))"
  by (simp add: clause_true_def)

lemma lit_true_num: "lit_true v (numeral k) = v (numeral k)"
  by (simp add: lit_true_def)

lemma lit_true_neg_num: "lit_true v (- numeral k) = (\<not> v (numeral k))"
  by (simp add: lit_true_def)

lemma lit_true_1: "lit_true v 1 = v 1"
  by (simp add: lit_true_def)

lemma lit_true_neg_1: "lit_true v (- 1) = (\<not> v 1)"
  by (simp add: lit_true_def)

ML \<open>
structure CNF_Link =
struct

fun list_of th = (case HOLogic.dest_Trueprop (Thm.prop_of th) of _ $ _ $ F => F | t => raise TERM ("list_of", [t]));

(* the theorems «clause_true v C», in order; the list may be built with @ *)
fun split_cnf th =
  let
    fun go th acc =
      (case list_of th of
         Const (\<^const_name>\<open>Nil\<close>, _) => acc
       | Const (\<^const_name>\<open>append\<close>, _) $ _ $ _ =>
           let val c = th RS @{thm formula_true_appendD}
           in go (c RS @{thm conjunct1}) (go (c RS @{thm conjunct2}) acc) end
       | Const (\<^const_name>\<open>Cons\<close>, _) $ _ $ _ =>
           let val c = th RS @{thm formula_true_ConsD}
           in (c RS @{thm conjunct1}) :: go (c RS @{thm conjunct2}) acc end
       | t => raise TERM ("split_cnf: not a list literal", [t]))
  in go th [] end;

fun clause_rule ctxt =
  Simplifier.full_simplify (fold Simplifier.add_simp
    @{thms clause_true_one clause_true_two lit_true_num lit_true_neg_num lit_true_1 lit_true_neg_1}
    (put_simpset HOL_basic_ss ctxt));

fun balanced [th] = th
  | balanced ths =
      let val (a, b) = chop (length ths div 2) ths
      in @{thm conjI} OF [balanced a, balanced b] end;

(* the premise is «formula_true v F» with F a list literal; the conclusion, the unfolded b_cnf v *)
fun link_tac ctxt =
  Subgoal.FOCUS (fn {context = ctxt', prems, ...} =>
    (case prems of
       [prem] =>
         let
           val cls = map (clause_rule ctxt') (split_cnf prem)
           val _ = writeln ("cnf_link: " ^ string_of_int (length cls) ^ " clauses")
         in resolve_tac ctxt' [balanced cls] 1 end
     | _ => no_tac)) ctxt;

fun define_one cb t lthy =
  let
    val ((c, (_, def)), lthy1) = Local_Theory.define ((cb, NoSyn), ((Thm.def_binding cb, []), t)) lthy
  in ((c, def), lthy1) end;

(* the literal list of the clauses of base.cnf, in pieces of 64; «b_lit_defs» collects the definitions *)
fun define_lit (b, base) lthy =
  let
    val T = \<^typ>\<open>int list\<close>
    val LT = HOLogic.listT T
    val file = Path.append (Resources.master_directory (Proof_Context.theory_of lthy)) (Path.explode (base ^ ".cnf"))
    val cls = LRAT_Replay.read_dimacs (File.read file)
    val items = map (HOLogic.mk_list \<^typ>\<open>int\<close> o map (HOLogic.mk_number \<^typ>\<open>int\<close>)) cls
    fun chunks [] = []
      | chunks xs = let val (a, b) = chop 64 xs in a :: chunks b end
    val cb = Binding.suffix_name "_lit" b
    val (cds, lthy1) = fold_map (fn (i, xs) => define_one (Binding.suffix_name ("_" ^ string_of_int i) cb)
                                   (HOLogic.mk_list T xs)) (map_index I (chunks items)) lthy
    val app = fn (a, b) => Const (\<^const_name>\<open>append\<close>, LT --> LT --> LT) $ a $ b
    val ((_, def), lthy2) = define_one cb (Library.foldr1 app (map fst cds)) lthy1
    val _ = writeln (Binding.print b ^ "_lit: " ^ string_of_int (length cls) ^ " clauses")
  in snd (Local_Theory.note ((Binding.suffix_name "_defs" cb, []), def :: map snd cds) lthy2) end;

end
\<close>

ML \<open>
  Outer_Syntax.local_theory \<^command_keyword>\<open>cnf_literal\<close>
    "b_lit :: int list list, the clauses of base.cnf as a list literal"
    (Parse.binding --| \<^keyword>\<open>=\<close> -- Parse.name >> CNF_Link.define_lit)
\<close>

method_setup cnf_link = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CNF_Link.link_tac ctxt 1))\<close>
  "from formula_true v [list literal] to the conjunction of lrat_import"

end
