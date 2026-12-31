(*  Title:      Star_Count.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Ten unions on the twenty free cells of the table of sixteen marks contain a pattern or are not stars.
*)

section \<open>Ten unions contain a pattern\<close>

theory Star_Count
  imports Count_Data CNF_Link
begin

paragraph \<open>Idea.\<close>

text \<open>The 190 pairs of free cells are distributed into a few lists such that two pairs of the same list are always a
  pattern. A set of unions without patterns takes at most one pair of each list, so ten unions meet ten lists. A counter
  over the lists turns this into a propositional formula, and the kernel replays a refutation of it.\<close>

paragraph \<open>Scope.\<close>

text \<open>Only numbers of unions appear here. What the numbers mean, and why a pattern matters, is in the theory
  \<open>Sixteen_Marks_Bound\<close>.\<close>

paragraph \<open>Open.\<close>

text \<open>Is there a proof short enough to be read? Fewer than thirty lists cover all the pairs, so ten unions have to
  meet more than a third of them.\<close>

subsection \<open>The patterns\<close>

fun pairs :: "nat list \<Rightarrow> nat list list" where
  "pairs [] = []"
| "pairs (x # xs) = map (\<lambda>y. [x, y]) xs @ pairs xs"

text \<open>Two different members of an increasing list appear among its pairs, the smaller first.\<close>

lemma pairs_member:
  "sorted_wrt (<) c \<Longrightarrow> a \<in> set c \<Longrightarrow> b \<in> set c \<Longrightarrow> a < b \<Longrightarrow> [a, b] \<in> set (pairs c)"
  by (induction c) auto

text \<open>The patterns: any two unions of the same list, and some more. Each has a certificate in the theory
  \<open>Pattern_Data\<close>.\<close>

definition pats :: "nat list list" where
  "pats = concat (map pairs cliques) @ more_pats"

subsection \<open>The formula\<close>

definition n_cliques :: nat where
  "n_cliques = length cliques"

definition counter_var :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "counter_var i j = int (191 + n_cliques + (i - 1) * 10 + (j - 1))"

definition counter_step :: "nat \<Rightarrow> nat \<Rightarrow> int list list" where
  "counter_step i j =
    [- counter_var i j # (if j < i then [counter_var (i - 1) j] else []) @ [int (190 + i)]] @
    (if 1 < j then [- counter_var i j # (if j < i then [counter_var (i - 1) j] else []) @ [counter_var (i - 1) (j - 1)]] else [])"

text \<open>Only the counters that can still reach ten are used.\<close>

definition counter_clauses :: "int list list" where
  "counter_clauses = concat (map (\<lambda>i. concat (map (counter_step i) [max 1 (10 + i - n_cliques)..<Suc (min i 10)])) [1..<Suc n_cliques])
    @ [[counter_var n_cliques 10]]"

definition clique_clause :: "nat \<Rightarrow> int list" where
  "clique_clause q = - int (191 + q) # map (\<lambda>e. int (Suc e)) (cliques ! q)"

text \<open>A pattern or a path is not contained in the set of unions: one of its members is missing. These are the clauses
  with only negative literals.\<close>

definition misses :: "nat set \<Rightarrow> nat list \<Rightarrow> bool" where
  "misses U p \<longleftrightarrow> \<not> set p \<subseteq> U"

lemma misses_one: "misses U [e] \<longleftrightarrow> e \<notin> U"
  unfolding misses_def by simp

lemma misses_two: "misses U (e # e' # es) \<longleftrightarrow> e \<notin> U \<or> misses U (e' # es)"
  unfolding misses_def by auto

subsection \<open>The valuation of a set of unions\<close>

definition meets :: "nat set \<Rightarrow> nat \<Rightarrow> bool" where
  "meets U q \<longleftrightarrow> (\<exists>e\<in>set (cliques ! q). e \<in> U)"

definition val :: "nat set \<Rightarrow> nat \<Rightarrow> bool" where
  "val U n = (if n \<le> 190 then n - 1 \<in> U
     else if n \<le> 190 + n_cliques then meets U (n - 191)
     else (n - (191 + n_cliques)) mod 10 < card {q. q < Suc ((n - (191 + n_cliques)) div 10) \<and> meets U q})"

lemma val_union: "e < 190 \<Longrightarrow> val U (Suc e) \<longleftrightarrow> e \<in> U"
  unfolding val_def by simp

lemma val_clique: "q < n_cliques \<Longrightarrow> val U (191 + q) \<longleftrightarrow> meets U q"
  unfolding val_def by simp

text \<open>The value of a counter variable. Reason: \<open>j - 1 < 10\<close>, so quotient and remainder recover \<open>i\<close> and \<open>j\<close>.\<close>

lemma val_counter:
  assumes "1 \<le> i" "1 \<le> j" "j \<le> 10"
  shows "lit_true (val U) (counter_var i j) \<longleftrightarrow> j \<le> card {q. q < i \<and> meets U q}"
    and "lit_true (val U) (- counter_var i j) \<longleftrightarrow> \<not> j \<le> card {q. q < i \<and> meets U q}"
proof -
  define k where "k = (i - 1) * 10 + (j - 1)"
  have small: "j - 1 < 10"
    using assms(2,3) by linarith
  have k: "k div 10 = i - 1" "k mod 10 = j - 1"
    unfolding k_def using small by (simp_all only: div_mult_self3 mod_mult_self3 mod_less div_less)
  have n: "counter_var i j = int (191 + n_cliques + k)"
    unfolding counter_var_def k_def by simp
  have "val U (191 + n_cliques + k) \<longleftrightarrow> j - 1 < card {q. q < Suc (i - 1) \<and> meets U q}"
    unfolding val_def by (simp add: k)
  moreover have "Suc (i - 1) = i"
    using assms(1) by simp
  ultimately have v: "val U (191 + n_cliques + k) \<longleftrightarrow> j \<le> card {q. q < i \<and> meets U q}"
    using assms(2) by (metis One_nat_def Suc_le_eq Suc_pred' zero_less_one order_less_le_trans)
  have pos: "0 < 191 + n_cliques + k"
    by simp
  show "lit_true (val U) (counter_var i j) \<longleftrightarrow> j \<le> card {q. q < i \<and> meets U q}"
    by (simp only: n lit_true_pos[OF pos] v)
  show "lit_true (val U) (- counter_var i j) \<longleftrightarrow> \<not> j \<le> card {q. q < i \<and> meets U q}"
    by (simp only: n lit_true_neg v)
qed

text \<open>One more list adds at most one, and only if the set of unions meets it.\<close>

lemma count_Suc:
  "card {q. q < Suc i \<and> meets U q} = card {q. q < i \<and> meets U q} + (if meets U i then 1 else 0)"
proof -
  have "{q. q < Suc i \<and> meets U q} = (if meets U i then insert i {q. q < i \<and> meets U q} else {q. q < i \<and> meets U q})"
    by (auto simp: less_Suc_eq)
  then show ?thesis
    by simp
qed

lemma count_le: "card {q. q < i \<and> meets U q} \<le> i"
proof -
  have "card {q. q < i \<and> meets U q} \<le> card {..<i}"
    by (rule card_mono) auto
  then show ?thesis
    by simp
qed

lemma counter_step_true:
  assumes i: "i \<le> n_cliques" and j: "1 \<le> j" "j \<le> 10" "j \<le> i"
  shows "formula_true (val U) (counter_step i j)"
proof -
  obtain i' where i': "i = Suc i'"
    using j(1,3) by (cases i) simp_all
  define K where "K = card {q. q < i' \<and> meets U q}"
  have "lit_true (val U) (int (190 + i)) = val U (191 + i')"
    unfolding i' by (subst lit_true_pos) simp_all
  then have y: "lit_true (val U) (int (190 + i)) \<longleftrightarrow> meets U i'"
    using val_clique[of i' U] i unfolding i' by simp
  have c: "card {q. q < i \<and> meets U q} = K + (if meets U i' then 1 else 0)"
    unfolding i' K_def by (rule count_Suc)
  have i1: "1 \<le> i"
    using j(1,3) by linarith
  have t: "lit_true (val U) (- counter_var i j) \<longleftrightarrow> \<not> j \<le> K + (if meets U i' then 1 else 0)"
    using val_counter(2)[OF i1 j(1,2), of U] unfolding c .
  have p: "lit_true (val U) (counter_var (i - 1) k) \<longleftrightarrow> k \<le> K" if "1 \<le> k" "k \<le> 10" "k < i" for k
  proof -
    have "1 \<le> i - 1" and ii: "i - 1 = i'"
      using that i' by simp_all
    then show ?thesis
      using val_counter(1)[of "i - 1" k U] that(1,2) unfolding ii K_def by blast
  qed
  have K: "K < i"
    using count_le[of i' U] unfolding K_def i' by simp
  define A where "A = (if j < i then [counter_var (i - 1) j] else [])"
  have A: "clause_true (val U) A \<longleftrightarrow> j \<le> K"
    using p[of j] j K unfolding A_def clause_true_def by auto
  have one: "clause_true (val U) (- counter_var i j # A @ [int (190 + i)])"
    using A t y unfolding clause_true_def by (cases "meets U i'") auto
  have two: "clause_true (val U) (- counter_var i j # A @ [counter_var (i - 1) (j - 1)])" if "1 < j"
  proof -
    have "lit_true (val U) (counter_var (i - 1) (j - 1)) \<longleftrightarrow> j - 1 \<le> K"
      by (rule p) (use that j in simp_all)
    then show ?thesis
      using A t unfolding clause_true_def by (cases "meets U i'") auto
  qed
  show ?thesis
    unfolding counter_step_def formula_true_def A_def[symmetric] using one two by simp
qed

lemma counter_true:
  assumes "10 \<le> card {q. q < n_cliques \<and> meets U q}"
  shows "formula_true (val U) counter_clauses"
proof -
  have n: "1 \<le> n_cliques"
    using assms by (cases n_cliques) simp_all
  have step: "formula_true (val U) (counter_step i j)"
    if "i \<in> set [1..<Suc n_cliques]" "j \<in> set [max 1 (10 + i - n_cliques)..<Suc (min i 10)]" for i j
    by (rule counter_step_true) (use that in auto)
  have "formula_true (val U)
      (concat (map (\<lambda>i. concat (map (counter_step i) [max 1 (10 + i - n_cliques)..<Suc (min i 10)])) [1..<Suc n_cliques]))"
    unfolding formula_true_def
  proof
    fix C
    assume "C \<in> set (concat (map (\<lambda>i. concat (map (counter_step i) [max 1 (10 + i - n_cliques)..<Suc (min i 10)])) [1..<Suc n_cliques]))"
    then obtain i j where "i \<in> set [1..<Suc n_cliques]" "j \<in> set [max 1 (10 + i - n_cliques)..<Suc (min i 10)]" "C \<in> set (counter_step i j)"
      by (auto simp only: set_concat set_map UN_iff)
    then show "clause_true (val U) C"
      using step unfolding formula_true_def by blast
  qed
  moreover have "clause_true (val U) [counter_var n_cliques 10]"
    unfolding clause_true_one using val_counter(1)[OF n, of 10 U] assms by simp
  ultimately show ?thesis
    unfolding counter_clauses_def formula_true_append by (simp add: formula_true_def)
qed

subsection \<open>What the data satisfy\<close>

text \<open>Every union is a pattern by itself or belongs to a list, and the lists are increasing. This is computed.\<close>

lemma covered: "list_all (\<lambda>e. e \<in> set singles \<or> list_ex (\<lambda>c. e \<in> set c) cliques) [0..<190]"
  unfolding cliques_defs singles_defs by code_simp

lemma increasing: "list_all (sorted_wrt (<)) cliques"
  unfolding cliques_defs by code_simp

subsection \<open>The refutation\<close>

text \<open>The formula of the file is taken from the file by \<open>lrat_import\<close>, and the kernel replays the refutation.\<close>

lrat_import z66 = "z66"

text \<open>The method \<open>count_link\<close> proves the formula of the file for the valuation of \<open>U\<close>, clause by clause and in the order of the
  file: first \<open>misses U p\<close> for the patterns and the paths, then the clauses of the lists and of the counter. If a clause,
  a literal or the order differs, the last resolution fails.\<close>

lemma list_all_ConsD: "list_all P (x # xs) \<Longrightarrow> P x \<and> list_all P xs"
  by simp

lemma val_member: "e < 190 \<Longrightarrow> e \<in> U \<longleftrightarrow> val U (Suc e)"
  by (simp add: val_union)

ML \<open>
structure Count_Link =
struct

fun conjuncts th =
  (case HOLogic.dest_Trueprop (Thm.prop_of th) of
     Const (\<^const_name>\<open>conj\<close>, _) $ _ $ _ => conjuncts (th RS @{thm conjunct1}) @ conjuncts (th RS @{thm conjunct2})
   | _ => [th]);

(* the theorems «P x», in order, from «list_all P [x, ...]» *)
fun members th =
  (case HOLogic.dest_Trueprop (Thm.prop_of th) of
     _ $ _ $ (Const (\<^const_name>\<open>Cons\<close>, _) $ _ $ _) =>
       let val c = th RS @{thm list_all_ConsD}
       in (c RS @{thm conjunct1}) :: members (c RS @{thm conjunct2}) end
   | _ $ _ $ Const (\<^const_name>\<open>Nil\<close>, _) => []
   | t => raise TERM ("members: not a list literal", [t]));

fun eval_arg ctxt = Conv.fconv_rule (HOLogic.Trueprop_conv (Conv.arg_conv (Code_Simp.dynamic_conv ctxt)));

(* «(e \<in> U) = val U (e + 1)» for each number below 190, with numerals *)
fun member_rules ctxt U =
  map (fn e =>
    let
      val ne = Thm.cterm_of ctxt (HOLogic.mk_number \<^typ>\<open>nat\<close> e)
      val th = Thm.instantiate' [] [SOME ne, SOME U] @{thm val_member}
      val small = Goal.prove_internal ctxt [] (Thm.cprem_of th 1) (fn _ => simp_tac ctxt 1)
    in
      Conv.fconv_rule (HOLogic.Trueprop_conv (Conv.arg_conv (Conv.arg_conv (Simplifier.rewrite ctxt)))) (small RS th)
    end) (0 upto 189);

fun tac ctxt =
  Subgoal.FOCUS (fn {context = ctxt', prems = [negative, rest], ...} =>
    let
      val U = Thm.cterm_of ctxt' (case HOLogic.dest_Trueprop (Thm.prop_of (hd (conjuncts negative))) of
                _ $ (_ $ U) $ _ => U | t => raise TERM ("count_link", [t]))
      val rules = member_rules ctxt' U
      val small = Simplifier.full_simplify (fold Simplifier.add_simp (@{thms misses_one misses_two} @ rules)
                    (put_simpset HOL_basic_ss ctxt'))
      fun chunk th =
        (case HOLogic.dest_Trueprop (Thm.prop_of th) of
           _ $ _ $ Const _ => members (Local_Defs.unfold0 ctxt' @{thms more_pats_defs paths_defs} th)
         | _ => members (eval_arg ctxt' (Local_Defs.unfold0 ctxt' @{thms cliques_defs} th)))
      val first = map small (maps chunk (conjuncts negative))
      val last = map (CNF_Link.clause_rule ctxt') (CNF_Link.split_cnf
        (eval_arg ctxt' (Local_Defs.unfold0 ctxt' @{thms counter_clauses_def counter_step_def counter_var_def
           clique_clause_def n_cliques_def cliques_defs} rest)))
      val _ = writeln ("count_link: " ^ string_of_int (length first) ^ " + " ^ string_of_int (length last) ^ " clauses")
    in resolve_tac ctxt' [CNF_Link.balanced (first @ last)] 1 end
   | _ => no_tac) ctxt;

end
\<close>

method_setup count_link = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (Count_Link.tac ctxt 1))\<close>
  "the formula of the file, clause by clause"

lemma no_model:
  assumes negative: "list_all (misses U) (pats @ paths)"
    and rest: "formula_true (val U) (map clique_clause [0..<n_cliques] @ counter_clauses)"
  shows False
proof -
  have "z66_cnf (val U)"
    using negative rest
    unfolding pats_def more_pats_def paths_def list_all_append z66_cnf_def
    by count_link
  then show False
    using z66[of "val U"] by simp
qed

subsection \<open>The theorem\<close>

text \<open>Reason: without patterns, two unions of the set belong to different lists. So the set meets at least ten
  lists, its valuation makes the formula true, and the formula is refuted.\<close>

theorem ten_unions_contain_pattern:
  assumes U: "U \<subseteq> {0..<190}" and card: "10 \<le> card U"
  shows "(\<exists>e\<in>set singles. e \<in> U) \<or> (\<exists>p\<in>set pats. set p \<subseteq> U) \<or> (\<exists>p\<in>set paths. set p \<subseteq> U)"
proof (rule ccontr)
  assume no: "\<not> ?thesis"
  have s: "e \<notin> U" if "e \<in> set singles" for e
    using no that by blast
  have p: "\<not> set q \<subseteq> U" if "q \<in> set (pats @ paths)" for q
    using no that by auto
  have ex: "\<exists>q. q < n_cliques \<and> e \<in> set (cliques ! q)" if e: "e \<in> U" for e
  proof -
    have "e \<in> set [0..<190]"
      using U e by auto
    then have "e \<in> set singles \<or> (\<exists>c\<in>set cliques. e \<in> set c)"
      using covered unfolding list_all_iff list_ex_iff by blast
    then obtain c where "c \<in> set cliques" "e \<in> set c"
      using s e by blast
    then show ?thesis
      unfolding n_cliques_def in_set_conv_nth[of c] by blast
  qed
  then obtain f where f: "\<And>e. e \<in> U \<Longrightarrow> f e < n_cliques \<and> e \<in> set (cliques ! f e)"
    by metis
  have pair: False if "a \<in> U" "b \<in> U" "f a = f b" "a < b" for a b
  proof -
    have "cliques ! f a \<in> set cliques"
      using f[OF that(1)] unfolding n_cliques_def by simp
    moreover have "a \<in> set (cliques ! f a)" "b \<in> set (cliques ! f a)"
      using f[OF that(1)] f[OF that(2)] that(3) by simp_all
    ultimately have "[a, b] \<in> set (pairs (cliques ! f a))"
      using pairs_member that(4) increasing unfolding list_all_iff by blast
    then have "[a, b] \<in> set pats"
      using \<open>cliques ! f a \<in> set cliques\<close> unfolding pats_def by auto
    then show False
      using p[of "[a, b]"] that(1,2) by simp
  qed
  have inj: "inj_on f U"
  proof (rule inj_onI)
    fix a b
    assume "a \<in> U" "b \<in> U" "f a = f b"
    then show "a = b"
      using pair[of a b] pair[of b a] by (cases a b rule: linorder_cases) simp_all
  qed
  have "card U = card (f ` U)"
    by (rule card_image[OF inj, symmetric])
  also have "\<dots> \<le> card {q. q < n_cliques \<and> meets U q}"
  proof (rule card_mono)
    show "f ` U \<subseteq> {q. q < n_cliques \<and> meets U q}"
      using f unfolding meets_def by blast
  qed simp
  finally have ten: "10 \<le> card {q. q < n_cliques \<and> meets U q}"
    using card by simp
  have neg: "list_all (misses U) (pats @ paths)"
    unfolding list_all_iff misses_def using p by blast
  have cl: "formula_true (val U) (map clique_clause [0..<n_cliques])"
    unfolding formula_true_def
  proof
    fix C
    assume "C \<in> set (map clique_clause [0..<n_cliques])"
    then obtain q where q: "q < n_cliques" and C: "C = clique_clause q"
      by auto
    show "clause_true (val U) C"
    proof (cases "meets U q")
      case True
      then obtain e where e: "e \<in> set (cliques ! q)" "e \<in> U"
        unfolding meets_def by blast
      then have "lit_true (val U) (int (Suc e))"
        using val_union[of e U] U by (subst lit_true_pos) auto
      then show ?thesis
        unfolding clause_true_def C clique_clause_def using e(1) by (auto simp del: of_nat_Suc)
    next
      case False
      then have "lit_true (val U) (- int (191 + q))"
        unfolding lit_true_neg using val_clique[OF q] by simp
      then show ?thesis
        unfolding clause_true_def C clique_clause_def by (simp del: of_nat_add)
    qed
  qed
  have "formula_true (val U) (map clique_clause [0..<n_cliques] @ counter_clauses)"
    unfolding formula_true_append using cl counter_true[OF ten] by blast
  from no_model[OF neg this] show False .
qed

end
