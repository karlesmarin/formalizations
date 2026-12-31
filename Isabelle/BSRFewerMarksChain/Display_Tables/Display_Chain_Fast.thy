(*  Title:      Display_Chain_Fast.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A faster executable control for local chains: the vanishing labels are kept in a nested list
   indexed by the first three entries of a label instead of one flat list. A chain that passes
   this control passes the control of theory Display_Chain.
*)

section \<open>A faster control for local chains\<close>

theory Display_Chain_Fast
  imports "Display_Chain.Display_Chain"
begin

type_synonym mark_table = "nat list list list list"

definition table_mem :: "mark_table \<Rightarrow> rectangle \<Rightarrow> bool" where
  "table_mem T t = (case t of (i, k, j, l) \<Rightarrow>
    i < length T \<and> k < length (T ! i) \<and> j < length (T ! i ! k) \<and> l \<in> set (T ! i ! k ! j))"

definition table_add :: "rectangle \<Rightarrow> mark_table \<Rightarrow> mark_table" where
  "table_add t T = (case t of (i, k, j, l) \<Rightarrow>
    T[i := (T ! i)[k := (T ! i ! k)[j := l # T ! i ! k ! j]]])"

definition table_empty :: "nat \<Rightarrow> nat \<Rightarrow> mark_table" where
  "table_empty m n = replicate m (replicate m (replicate n []))"

definition table_null :: "mark_table \<Rightarrow> grid_cell \<Rightarrow> grid_cell \<Rightarrow> bool" where
  "table_null T a b \<longleftrightarrow> fst a = fst b \<or> snd a = snd b \<or> table_mem T (rectangle_of a b)"

definition table_below :: "mark_table \<Rightarrow> rectangle list \<Rightarrow> bool" where
  "table_below T Z \<longleftrightarrow> (\<forall>t. table_mem T t \<longrightarrow> t \<in> set Z)"

fun chain_run_table ::
  "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> chain_step list \<Rightarrow> grid_cell list \<Rightarrow> mark_table \<Rightarrow> mark_table option" where
  "chain_run_table m n C [] A T = Some T"
| "chain_run_table m n C (Activate c # ps) A T =
    (case map_of C c of None \<Rightarrow> None
     | Some L \<Rightarrow> if \<forall>a \<in> set (c # L). \<forall>b \<in> set (c # L). table_null T a b
        then chain_run_table m n C ps (c # A) T else None)"
| "chain_run_table m n C (Mark_Zero x b c # ps) A T =
    (case map_of C c of None \<Rightarrow> None
     | Some L \<Rightarrow> if c \<in> set A \<and> x \<in> set (c # L) \<and> in_grid m n b \<and> (\<forall>y \<in> set (c # L). y = x \<or> table_null T y b)
        then chain_run_table m n C ps A (table_add (rectangle_of x b) T) else None)"

definition chain_check_table :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> chain_step list \<Rightarrow> bool" where
  "chain_check_table m n C ps \<longleftrightarrow> wf_display m n C \<and>
    (case chain_run_table m n C ps [] (table_empty m n) of None \<Rightarrow> False
     | Some T \<Rightarrow> \<forall>a \<in> set (basis_cells m n C). \<forall>b \<in> set (basis_cells m n C). table_null T a b)"

lemma table_mem_add:
  assumes "table_mem (table_add t T) u"
  shows "u = t \<or> table_mem T u"
proof -
  obtain i k j l where u: "u = (i, k, j, l)"
    by (cases u)
  obtain a b c d where t: "t = (a, b, c, d)"
    by (cases t)
  have add: "table_add t T = T[a := (T ! a)[b := (T ! a ! b)[c := d # T ! a ! b ! c]]]"
    by (simp add: table_add_def t)
  show ?thesis
  proof (cases "a < length T \<and> b < length (T ! a) \<and> c < length (T ! a ! b)")
    case False
    then consider "length T \<le> a" | "a < length T" "length (T ! a) \<le> b"
      | "a < length T" "b < length (T ! a)" "length (T ! a ! b) \<le> c"
      by linarith
    then have "table_add t T = T"
      unfolding add by cases (simp_all add: list_update_beyond)
    then show ?thesis
      using assms by simp
  next
    case True
    then have ab: "a < length T" "b < length (T ! a)" "c < length (T ! a ! b)"
      by auto
    have len1: "length (table_add t T) = length T"
      by (simp add: add)
    have len2: "length (table_add t T ! i') = length (T ! i')" for i'
      using ab by (cases "i' = a") (simp_all add: add)
    have len3: "length (table_add t T ! i' ! k') = length (T ! i' ! k')" for i' k'
      using ab by (cases "i' = a"; cases "k' = b") (simp_all add: add)
    have val: "table_add t T ! i ! k ! j = (if i = a \<and> k = b \<and> j = c then d # T ! a ! b ! c else T ! i ! k ! j)"
      using ab by (cases "i = a"; cases "k = b"; cases "j = c") (simp_all add: add)
    show ?thesis
      using assms unfolding u table_mem_def prod.case len1 len2 len3 val
      by (auto simp: t split: if_splits)
  qed
qed

lemma table_mem_empty: "\<not> table_mem (table_empty m n) t"
  unfolding table_mem_def table_empty_def by (auto split: prod.splits)

lemma table_null_imp_null:
  assumes "table_below T Z" "table_null T a b"
  shows "known_zero Z a b"
  using assms unfolding table_below_def table_null_def known_zero_def by blast

lemma table_below_add:
  assumes "table_below T Z"
  shows "table_below (table_add t T) (t # Z)"
  using assms table_mem_add unfolding table_below_def by fastforce

lemma chain_run_table_sound:
  assumes "chain_run_table m n C ps A T = Some T'" "table_below T Z"
  shows "\<exists>Z'. chain_run m n C ps A Z = Some Z' \<and> table_below T' Z'"
  using assms
proof (induction ps arbitrary: A T Z)
  case Nil
  then show ?case
    by simp
next
  case (Cons s ps)
  show ?case
  proof (cases s)
    case (Activate c)
    then obtain L where L: "map_of C c = Some L"
      and z: "\<forall>a \<in> set (c # L). \<forall>b \<in> set (c # L). table_null T a b"
      and r: "chain_run_table m n C ps (c # A) T = Some T'"
      using Cons.prems(1) by (auto split: option.splits if_splits)
    have "\<forall>a \<in> set (c # L). \<forall>b \<in> set (c # L). known_zero Z a b"
      using z table_null_imp_null[OF Cons.prems(2)] by blast
    then have "chain_run m n C (s # ps) A Z = chain_run m n C ps (c # A) Z"
      unfolding Activate chain_run.simps L option.case by (rule if_P)
    then show ?thesis
      using Cons.IH[OF r Cons.prems(2)] by simp
  next
    case (Mark_Zero x b c)
    then obtain L where L: "map_of C c = Some L"
      and h: "c \<in> set A" "x \<in> set (c # L)" "in_grid m n b"
      and z: "\<forall>y \<in> set (c # L). y = x \<or> table_null T y b"
      and r: "chain_run_table m n C ps A (table_add (rectangle_of x b) T) = Some T'"
      using Cons.prems(1) by (auto split: option.splits if_splits)
    have "c \<in> set A \<and> x \<in> set (c # L) \<and> in_grid m n b \<and> (\<forall>y \<in> set (c # L). y = x \<or> known_zero Z y b)"
      using h z table_null_imp_null[OF Cons.prems(2)] by blast
    then have "chain_run m n C (s # ps) A Z = chain_run m n C ps A (rectangle_of x b # Z)"
      unfolding Mark_Zero chain_run.simps L option.case by (rule if_P)
    then show ?thesis
      using Cons.IH[OF r table_below_add[OF Cons.prems(2)]] by simp
  qed
qed

theorem chain_check_table_sound:
  assumes "chain_check_table m n C ps"
  shows "chain_check m n C ps"
proof -
  obtain T where wf: "wf_display m n C"
    and r: "chain_run_table m n C ps [] (table_empty m n) = Some T"
    and z: "\<forall>a \<in> set (basis_cells m n C). \<forall>b \<in> set (basis_cells m n C). table_null T a b"
    using assms unfolding chain_check_table_def by (auto split: option.splits)
  have "table_below (table_empty m n) []"
    by (simp add: table_below_def table_mem_empty)
  then obtain Z where Z: "chain_run m n C ps [] [] = Some Z" "table_below T Z"
    using chain_run_table_sound[OF r] by blast
  then show ?thesis
    unfolding chain_check_def using wf z table_null_imp_null by fastforce
qed

end
