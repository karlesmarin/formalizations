(*  Title:      Cross_Certificate.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A checked elimination certificate for the independence of the products of the forms of a
   block with the forms of a twisted copy of it.
*)

section \<open>Certificates for the independence of the products of two blocks\<close>

theory Cross_Certificate
  imports Display_Gram
begin

paragraph \<open>Idea.\<close>

text \<open>A linear relation among the products gives linear equations with integer coefficients for its own coefficients. A certificate lists combinations of these equations that isolate the unknowns one after another, so checking it needs only integer arithmetic.\<close>

paragraph \<open>Scope.\<close>

text \<open>The certificate proves independence for one block and one matrix. It does not say how to find the matrix, and a failed run proves nothing.\<close>

paragraph \<open>Open.\<close>

text \<open>Is there a condition on the block, simpler than this elimination, that decides whether such a matrix exists?\<close>

subsection \<open>Sparse integer linear forms\<close>

type_synonym 'u linform = "('u \<times> int) list"

definition lf_value :: "('u \<Rightarrow> real) \<Rightarrow> 'u linform \<Rightarrow> real" where
  "lf_value X L = (\<Sum>t\<leftarrow>L. of_int (snd t) * X (fst t))"

fun lf_add :: "'u \<Rightarrow> int \<Rightarrow> 'u linform \<Rightarrow> 'u linform" where
  "lf_add u c [] = [(u, c)]"
| "lf_add u c ((v, d) # L) = (if u = v then (v, c + d) # L else (v, d) # lf_add u c L)"

definition lf_comb :: "(int \<times> 'u linform) list \<Rightarrow> 'u linform" where
  "lf_comb ts = foldr (\<lambda>t. lf_add (fst t) (snd t))
     (concat (map (\<lambda>p. map (\<lambda>t. (fst t, fst p * snd t)) (snd p)) ts)) []"

text \<open>Adding a term to a sparse form adds its value. Reason: the function either merges it with the term of the same unknown or puts it at the end.\<close>

lemma lf_value_add [simp]: "lf_value X (lf_add u c L) = of_int c * X u + lf_value X L"
  by (induction u c L rule: lf_add.induct) (simp_all add: lf_value_def algebra_simps)

text \<open>Collecting equal unknowns does not change the value. Reason: add the terms one at a time.\<close>

lemma lf_value_foldr:
  "lf_value X (foldr (\<lambda>t. lf_add (fst t) (snd t)) ts []) = lf_value X ts"
proof (induction ts)
  case Nil
  then show ?case
    by simp
next
  case (Cons a ts)
  have "lf_value X (a # ts) = of_int (snd a) * X (fst a) + lf_value X ts"
    by (simp add: lf_value_def)
  then show ?case
    using Cons by simp
qed

text \<open>Scaling the coefficients scales the value. Reason: distributivity.\<close>

lemma lf_value_scale: "lf_value X (map (\<lambda>t. (fst t, a * snd t)) L) = of_int a * lf_value X L"
  by (induction L) (simp_all add: lf_value_def algebra_simps)

text \<open>The value of a concatenation is the sum of the values. Reason: the value is a sum over the list.\<close>

lemma lf_value_append [simp]: "lf_value X (K @ L) = lf_value X K + lf_value X L"
  by (simp add: lf_value_def)

text \<open>A combination of equations that hold is an equation that holds. Reason: its value is the same combination of zeros.\<close>

lemma lf_value_comb:
  assumes "\<And>p. p \<in> set ts \<Longrightarrow> lf_value X (snd p) = 0"
  shows "lf_value X (lf_comb ts) = 0"
proof -
  have "lf_value X (concat (map (\<lambda>p. map (\<lambda>t. (fst t, fst p * snd t)) (snd p)) ts)) = 0"
    using assms
  proof (induction ts)
    case Nil
    then show ?case
      by (simp add: lf_value_def)
  next
    case (Cons p ts)
    then show ?case
      by (simp add: lf_value_scale)
  qed
  then show ?thesis
    by (simp add: lf_comb_def lf_value_foldr)
qed

subsection \<open>Elimination\<close>

text \<open>The unknowns are pairs; the ones already known to vanish are kept in one list for each
first component.\<close>

definition marked :: "nat list list \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "marked Z u \<longleftrightarrow> fst u < length Z \<and> snd u \<in> set (Z ! fst u)"

definition mark :: "nat \<times> nat \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "mark u Z = Z[fst u := snd u # Z ! fst u]"

definition isolates :: "nat list list \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat) linform \<Rightarrow> bool" where
  "isolates Z u L \<longleftrightarrow> (\<forall>t \<in> set L. snd t = 0 \<or> fst t = u \<or> marked Z (fst t)) \<and>
     sum_list (map snd (filter (\<lambda>t. fst t = u) L)) \<noteq> 0"

text \<open>A step names an unknown and an integer combination of equations (table and row) in which
all other unknowns already vanish.\<close>

type_synonym elim_step = "(nat \<times> nat) \<times> (int \<times> nat \<times> nat) list"

fun elim_run ::
  "(nat \<times> nat) linform list list \<Rightarrow> elim_step list \<Rightarrow> nat list list \<Rightarrow> nat list list option" where
  "elim_run E [] Z = Some Z"
| "elim_run E ((u, cs) # ps) Z =
    (if (\<forall>c \<in> set cs. fst (snd c) < length E \<and> snd (snd c) < length (E ! fst (snd c))) \<and>
        isolates Z u (lf_comb (map (\<lambda>c. (fst c, E ! fst (snd c) ! snd (snd c))) cs))
     then elim_run E ps (mark u Z) else None)"

text \<open>If only one unknown of an equation is not yet known to vanish, it vanishes too. Reason: the equation becomes that unknown times the sum of its coefficients, which is not zero.\<close>

lemma isolates_zero:
  assumes iso: "isolates Z u L" and zero: "\<And>v. marked Z v \<Longrightarrow> X v = 0" and val: "lf_value X L = 0"
  shows "X u = 0"
proof -
  have "lf_value X L = of_int (sum_list (map snd (filter (\<lambda>t. fst t = u) L))) * X u"
  proof -
    have "\<forall>t \<in> set L. snd t = 0 \<or> fst t = u \<or> X (fst t) = 0"
      using iso zero unfolding isolates_def by blast
    then show ?thesis
      by (induction L) (auto simp: lf_value_def algebra_simps)
  qed
  moreover have "sum_list (map snd (filter (\<lambda>t. fst t = u) L)) \<noteq> 0"
    using iso by (simp add: isolates_def)
  ultimately show ?thesis
    using val by (metis mult_eq_0_iff of_int_eq_0_iff)
qed

text \<open>Marking \<open>u\<close> adds no other unknown. Reason: only \<open>snd u\<close> is put into the list of \<open>fst u\<close>.\<close>

lemma marked_mark:
  assumes "marked (mark u Z) v"
  shows "v = u \<or> marked Z v"
  using assms unfolding marked_def mark_def
  by (cases "fst v = fst u") (auto simp: prod_eq_iff)

text \<open>If the run succeeds, every marked unknown vanishes in every solution of the equations. Reason: by induction on the steps, each step combines valid equations and isolates one unknown.\<close>

lemma elim_run_sound:
  assumes "elim_run E ps Z = Some Z'"
    and "\<And>L. L \<in> set (concat E) \<Longrightarrow> lf_value X L = 0"
    and "\<And>v. marked Z v \<Longrightarrow> X v = 0"
    and "marked Z' u"
  shows "X u = 0"
  using assms
proof (induction E ps Z rule: elim_run.induct)
  case (1 E Z)
  then show ?case
    by simp
next
  case (2 E w cs ps Z)
  let ?L = "lf_comb (map (\<lambda>c. (fst c, E ! fst (snd c) ! snd (snd c))) cs)"
  have range: "\<forall>c \<in> set cs. fst (snd c) < length E \<and> snd (snd c) < length (E ! fst (snd c))"
    and iso: "isolates Z w ?L" and run: "elim_run E ps (mark w Z) = Some Z'"
    using "2.prems"(1) by (auto split: if_splits)
  have val: "lf_value X ?L = 0"
  proof (rule lf_value_comb)
    fix p assume "p \<in> set (map (\<lambda>c. (fst c, E ! fst (snd c) ! snd (snd c))) cs)"
    then obtain c where c: "c \<in> set cs" and p: "snd p = E ! fst (snd c) ! snd (snd c)"
      by auto
    then have "snd p \<in> set (concat E)"
      using range by (auto intro!: bexI[of _ "E ! fst (snd c)"])
    then show "lf_value X (snd p) = 0"
      by (rule "2.prems"(2))
  qed
  have "X w = 0"
    by (rule isolates_zero[OF iso "2.prems"(3) val])
  then have "X v = 0" if "marked (mark w Z) v" for v
    using marked_mark[OF that] "2.prems"(3) by blast
  then show ?case
    using "2.IH"[OF _ run "2.prems"(2)] range iso "2.prems"(4) by blast
qed

subsection \<open>The equations of a block and its twisted copy\<close>

text \<open>\<open>F\<close> lists the cells of the forms of the block and \<open>A\<close> is an integer matrix, as a list of
rows. The twisted copy has \<open>b + A b\<close> in place of \<open>b\<close>.\<close>

definition entry :: "int list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "entry A q k = A ! q ! k"

definition coef :: "grid_cell list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "coef F i r k = int (length (filter (\<lambda>c. c = (r, k)) (F ! i)))"

definition twisted_coef :: "grid_cell list list \<Rightarrow> int list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "twisted_coef F A j t k =
     (\<Sum>c\<leftarrow>F ! j. if fst c = t then (if snd c = k then 1 else 0) + entry A (snd c) k else 0)"

text \<open>The linear syzygies of the block: one linear form for each row and each pair of columns, in
the unknowns (form, column).\<close>

definition syzygy :: "grid_cell list list \<Rightarrow> nat \<times> nat \<times> nat \<Rightarrow> (nat \<times> nat) linform" where
  "syzygy F e = (case e of (r, k, l) \<Rightarrow>
     map (\<lambda>i. ((i, l), coef F i r k)) (filter (\<lambda>i. coef F i r k \<noteq> 0) [0..<length F]) @
     map (\<lambda>i. ((i, k), coef F i r l)) (filter (\<lambda>i. coef F i r l \<noteq> 0) [0..<length F]))"

definition reduced_rows ::
  "grid_cell list list \<Rightarrow> (int \<times> nat \<times> nat \<times> nat) list list \<Rightarrow> (nat \<times> nat) linform list" where
  "reduced_rows F R = map (\<lambda>cs. filter (\<lambda>t. snd t \<noteq> 0)
     (lf_comb (map (\<lambda>c. (fst c, syzygy F (snd c))) cs))) R"

definition syzygies_in_range :: "nat \<Rightarrow> nat \<Rightarrow> (int \<times> nat \<times> nat \<times> nat) list list \<Rightarrow> bool" where
  "syzygies_in_range m n R \<longleftrightarrow>
     (\<forall>cs \<in> set R. \<forall>(a, r, k, l) \<in> set cs. r < m \<and> k < n \<and> l < n)"

definition twisted_column ::
  "grid_cell list list \<Rightarrow> int list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list" where
  "twisted_column F A t k = filter (\<lambda>p. snd p \<noteq> 0)
     (map (\<lambda>j. (j, twisted_coef F A j t k)) [0..<length F])"

definition substitute ::
  "(nat \<Rightarrow> (nat \<times> int) list) \<Rightarrow> (nat \<times> nat) linform \<Rightarrow> (nat \<times> nat) linform" where
  "substitute col L =
     concat (map (\<lambda>t. map (\<lambda>p. ((fst (fst t), fst p), snd t * snd p)) (col (snd (fst t)))) L)"

definition equations ::
  "grid_cell list list \<Rightarrow> int list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) linform list
     \<Rightarrow> (nat \<times> nat) linform list list" where
  "equations F A m n rws = map (\<lambda>t.
     let cols = map (twisted_column F A t) [0..<n] in map (substitute (\<lambda>k. cols ! k)) rws) [0..<m]"

definition columns_below :: "nat \<Rightarrow> (nat \<times> nat) linform \<Rightarrow> bool" where
  "columns_below n L \<longleftrightarrow> (\<forall>t \<in> set L. snd (fst t) < n)"

text \<open>The value of a form given by an index list. Reason: this is the definition.\<close>

lemma lf_value_map:
  "lf_value X (map (\<lambda>i. (u i, c i)) is) = (\<Sum>i\<leftarrow>is. of_int (c i) * X (u i))"
  by (simp add: lf_value_def o_def)

text \<open>Leaving out the zero coefficients does not change the sum. Reason: those terms are zero.\<close>

lemma sum_list_nonzero:
  fixes c :: "nat \<Rightarrow> int" and h :: "nat \<Rightarrow> real"
  shows "(\<Sum>i\<leftarrow>filter (\<lambda>i. c i \<noteq> 0) [0..<s]. of_int (c i) * h i) = (\<Sum>i<s. of_int (c i) * h i)"
proof -
  have "(\<Sum>i\<leftarrow>filter (\<lambda>i. c i \<noteq> 0) [0..<s]. of_int (c i) * h i)
      = (\<Sum>i\<leftarrow>[0..<s]. of_int (c i) * h i)"
    by (rule sum_list_map_filter) simp
  then show ?thesis
    by (simp add: sum.distinct_set_conv_list[symmetric] atLeast0LessThan)
qed

text \<open>Replacing each unknown by a combination of new unknowns gives the same value. Reason: \<open>Y\<close> is defined by those combinations, and the value is linear.\<close>

lemma lf_value_substitute:
  assumes "columns_below n L"
    and "\<And>i k. k < n \<Longrightarrow> Y (i, k) = (\<Sum>p\<leftarrow>col k. of_int (snd p) * X (i, fst p))"
  shows "lf_value X (substitute col L) = lf_value Y L"
  using assms(1)
proof (induction L)
  case Nil
  then show ?case
    by (simp add: substitute_def lf_value_def)
next
  case (Cons t L)
  have k: "snd (fst t) < n" and L: "columns_below n L"
    using Cons.prems by (simp_all add: columns_below_def)
  have Y: "Y (fst t) = (\<Sum>p\<leftarrow>col (snd (fst t)). of_int (snd p) * X (fst (fst t), fst p))"
    using assms(2)[OF k, of "fst (fst t)"] by simp
  have "lf_value X (map (\<lambda>p. ((fst (fst t), fst p), snd t * snd p)) (col (snd (fst t))))
      = of_int (snd t) * Y (fst t)"
    unfolding Y lf_value_def
    by (simp add: o_def sum_list_const_mult[symmetric] mult.assoc)
  moreover have "substitute col (t # L)
      = map (\<lambda>p. ((fst (fst t), fst p), snd t * snd p)) (col (snd (fst t))) @ substitute col L"
    by (simp add: substitute_def)
  moreover have "lf_value Y (t # L) = of_int (snd t) * Y (fst t) + lf_value Y L"
    by (simp add: lf_value_def)
  ultimately show ?case
    using Cons.IH[OF L] by simp
qed

subsection \<open>Soundness of the certificate\<close>

definition twist_matrix ::
  "(nat \<Rightarrow> 'n::finite) \<Rightarrow> nat \<Rightarrow> int list list \<Rightarrow> real^'n \<Rightarrow> real^'n" where
  "twist_matrix \<kappa> n A b =
     (\<chi> a. \<Sum>k<n. of_int (entry A (the_inv_into {..<n} \<kappa> a) k) * b $ \<kappa> k)"

text \<open>The map given by an integer matrix is linear. Reason: each coordinate is a combination of the coordinates of \<open>b\<close>.\<close>

lemma linear_twist_matrix: "linear (twist_matrix \<kappa> n A)"
  unfolding twist_matrix_def
  by (intro linearI)
    (simp_all add: vec_eq_iff algebra_simps sum.distrib sum_distrib_left)

text \<open>The coordinate of number \<open>q\<close> uses the row \<open>q\<close> of the matrix. Reason: \<open>\<kappa>\<close> is injective on the numbers below \<open>n\<close>.\<close>

lemma twist_matrix_nth:
  assumes "bij_betw \<kappa> {..<n} UNIV" "q < n"
  shows "twist_matrix \<kappa> n A b $ \<kappa> q = (\<Sum>k<n. of_int (entry A q k) * b $ \<kappa> k)"
  using assms by (simp add: twist_matrix_def the_inv_into_f_f bij_betw_imp_inj_on)

definition square_zero :: "nat \<Rightarrow> int list list \<Rightarrow> bool" where
  "square_zero n A \<longleftrightarrow>
     (\<forall>q \<in> set [0..<n]. \<forall>k \<in> set [0..<n]. (\<Sum>p\<leftarrow>[0..<n]. entry A q p * entry A p k) = 0)"

text \<open>If the integer matrix has square zero, applying the map twice gives zero. Reason: the two sums can be exchanged, and the entries of the square of the matrix appear.\<close>

lemma twist_matrix_square:
  assumes \<kappa>: "bij_betw \<kappa> {..<n} (UNIV :: 'n::finite set)" and A: "square_zero n A"
  shows "twist_matrix \<kappa> n A (twist_matrix \<kappa> n A b) = 0"
proof -
  have zero: "(\<Sum>k<n. of_int (entry A q k) * twist_matrix \<kappa> n A b $ \<kappa> k) = 0" if q: "q < n" for q
  proof -
    have "(\<Sum>k<n. of_int (entry A q k) * twist_matrix \<kappa> n A b $ \<kappa> k)
        = (\<Sum>k<n. \<Sum>l<n. of_int (entry A q k * entry A k l) * b $ \<kappa> l)"
      by (intro sum.cong refl)
        (simp add: twist_matrix_nth[OF \<kappa>] sum_distrib_left mult.assoc)
    also have "\<dots> = (\<Sum>l<n. of_int (\<Sum>k<n. entry A q k * entry A k l) * b $ \<kappa> l)"
      by (subst sum.swap) (simp add: sum_distrib_right)
    also have "\<dots> = 0"
      using A q unfolding square_zero_def
      by (intro sum.neutral) (simp add: sum.distinct_set_conv_list[symmetric] atLeast0LessThan)
    finally show ?thesis .
  qed
  have "twist_matrix \<kappa> n A (twist_matrix \<kappa> n A b) $ a = 0" for a
  proof -
    obtain q where q: "q < n" and a: "a = \<kappa> q"
      using bij_betw_imp_surj_on[OF \<kappa>] by (metis UNIV_I imageE lessThan_iff)
    show ?thesis
      unfolding a twist_matrix_nth[OF \<kappa> q, of A "twist_matrix \<kappa> n A b"] by (rule zero[OF q])
  qed
  then show ?thesis
    by (simp add: vec_eq_iff)
qed

text \<open>At a unit vector \<open>x\<close> only the cells of that row remain. Reason: the other coordinates of \<open>x\<close> are zero.\<close>

lemma cells_form_axis:
  assumes "inj_on \<rho> {..<m}" "r < m" "\<forall>c \<in> set cs. fst c < m"
  shows "cells_form \<rho> \<kappa> cs (axis (\<rho> r) 1) b = (\<Sum>c\<leftarrow>cs. if fst c = r then b $ \<kappa> (snd c) else 0)"
  unfolding cells_form_def using assms
  by (intro arg_cong[where f = sum_list] map_cong refl) (auto simp: axis_def inj_on_eq_iff)

text \<open>Adding one for each occurrence of a cell counts the occurrences. Reason: induction on the list.\<close>

lemma count_column:
  "(\<Sum>c\<leftarrow>cs. if fst c = r then (if snd c = k then (1::real) else 0) else 0)
     = of_nat (length (filter (\<lambda>c. c = (r, k)) cs))"
  by (induction cs) (auto simp: prod_eq_iff)

definition in_range :: "nat \<Rightarrow> nat \<Rightarrow> grid_cell list list \<Rightarrow> bool" where
  "in_range m n F \<longleftrightarrow> (\<forall>cs \<in> set F. \<forall>c \<in> set cs. fst c < m \<and> snd c < n)"

definition certifies :: "(nat \<times> nat) linform list list \<Rightarrow> elim_step list \<Rightarrow> nat \<Rightarrow> bool" where
  "certifies E ps s \<longleftrightarrow> (case elim_run E ps (replicate s []) of None \<Rightarrow> False
     | Some Z \<Rightarrow> \<forall>i \<in> set [0..<s]. \<forall>j \<in> set [0..<s]. marked Z (i, j))"

text \<open>A successful run proves that the products of the forms of the block with those of the twisted copy are independent. Reason: put unit vectors for \<open>x\<close> and \<open>z\<close>, and \<open>b\<close> equal to a unit vector or to a sum of two. The vanishing of the combination then gives the integer equations of the certificate for the coefficients \<open>C i j\<close>, and the run leaves only the zero solution.\<close>

theorem cross_independent_certificate:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes \<rho>: "bij_betw \<rho> {..<m} (UNIV :: 'm set)" and \<kappa>: "bij_betw \<kappa> {..<n} (UNIV :: 'n set)"
    and F: "in_range m n F"
    and R: "syzygies_in_range m n R" and rws: "reduced_rows F R = rws" and below: "\<forall>L \<in> set rws. columns_below n L"
    and eqs: "equations F A m n rws = E" and check: "certifies E ps (length F)"
  shows "cross_independent (length F) (\<lambda>i. cells_form \<rho> \<kappa> (F ! i))
      (length F) (\<lambda>j x b. cells_form \<rho> \<kappa> (F ! j) x (twist (twist_matrix \<kappa> n A) 1 b))"
  unfolding cross_independent_def
proof (intro allI impI)
  define s where "s = length F"
  obtain Z where run: "elim_run (equations F A m n rws) ps (replicate (length F) []) = Some Z"
    and all: "\<forall>i \<in> set [0..<length F]. \<forall>j \<in> set [0..<length F]. marked Z (i, j)"
    using check unfolding certifies_def eqs by (auto split: option.splits)
  define T where "T = twist (twist_matrix \<kappa> n A) 1"
  fix C i j
  assume "\<forall>x z b. (\<Sum>i<length F. \<Sum>j<length F.
      C i j * (cells_form \<rho> \<kappa> (F ! i) x b
        * cells_form \<rho> \<kappa> (F ! j) z (twist (twist_matrix \<kappa> n A) 1 b))) = 0"
    and i: "i < length F" and j: "j < length F"
  then have C: "(\<Sum>i<s. \<Sum>j<s. C i j * (cells_form \<rho> \<kappa> (F ! i) x b
      * cells_form \<rho> \<kappa> (F ! j) z (T b))) = 0" for x z b
    by (simp add: s_def T_def)
  have inj: "inj_on \<rho> {..<m}" "inj_on \<kappa> {..<n}"
    using \<rho> \<kappa> by (simp_all add: bij_betw_imp_inj_on)
  have cells: "\<forall>c \<in> set (F ! i). fst c < m \<and> snd c < n" if "i < s" for i
    using F that unfolding in_range_def s_def by (meson nth_mem)
  have lin: "linear T"
    unfolding T_def by (rule linear_twist[OF linear_twist_matrix])
  have bil: "bilinear (cells_form \<rho> \<kappa> cs)" for cs
    by (rule bilinear_cells_form)
  have first: "cells_form \<rho> \<kappa> (F ! i) (axis (\<rho> r) 1) (axis (\<kappa> k) 1) = of_int (coef F i r k)"
    if i: "i < s" and r: "r < m" and k: "k < n" for i r k
  proof -
    have "cells_form \<rho> \<kappa> (F ! i) (axis (\<rho> r) 1) (axis (\<kappa> k) 1)
        = (\<Sum>c\<leftarrow>F ! i. if fst c = r then axis (\<kappa> k) 1 $ \<kappa> (snd c) else 0)"
      using cells[OF i] r by (intro cells_form_axis[OF inj(1)]) auto
    also have "\<dots> = (\<Sum>c\<leftarrow>F ! i. if fst c = r then (if snd c = k then 1 else 0) else 0)"
      using cells[OF i] k inj(2)
      by (intro arg_cong[where f = sum_list] map_cong refl) (auto simp: axis_def inj_on_eq_iff)
    finally show ?thesis
      by (simp add: count_column coef_def)
  qed
  have second: "cells_form \<rho> \<kappa> (F ! j) (axis (\<rho> t) 1) (T (axis (\<kappa> k) 1))
      = of_int (twisted_coef F A j t k)"
    if j: "j < s" and t: "t < m" and k: "k < n" for j t k
  proof -
    have T: "T (axis (\<kappa> k) 1) $ \<kappa> q = (if q = k then 1 else 0) + of_int (entry A q k)"
      if q: "q < n" for q
    proof -
      have "(\<Sum>l<n. of_int (entry A q l) * axis (\<kappa> k) 1 $ \<kappa> l)
          = (\<Sum>l<n. if l = k then of_int (entry A q l) else (0::real))"
        using k inj(2) by (intro sum.cong) (auto simp: axis_def inj_on_eq_iff)
      then show ?thesis
        using q k inj(2)
        by (auto simp: T_def twist_def twist_matrix_nth[OF \<kappa>] axis_def inj_on_eq_iff)
    qed
    have "cells_form \<rho> \<kappa> (F ! j) (axis (\<rho> t) 1) (T (axis (\<kappa> k) 1))
        = (\<Sum>c\<leftarrow>F ! j. if fst c = t then T (axis (\<kappa> k) 1) $ \<kappa> (snd c) else 0)"
      using cells[OF j] t by (intro cells_form_axis[OF inj(1)]) auto
    also have "\<dots> = (\<Sum>c\<leftarrow>F ! j. of_int (if fst c = t
        then (if snd c = k then 1 else 0) + entry A (snd c) k else 0))"
      using cells[OF j] by (intro arg_cong[where f = sum_list] map_cong refl) (auto simp: T)
    also have "\<dots> = of_int (twisted_coef F A j t k)"
    proof -
      have "(\<Sum>c\<leftarrow>cs. real_of_int (h c)) = of_int (\<Sum>c\<leftarrow>cs. h c)"
        for cs :: "grid_cell list" and h
        by (induction cs) simp_all
      then show ?thesis
        unfolding twisted_coef_def .
    qed
    finally show ?thesis .
  qed
  define g where "g t u = (\<Sum>j<s. of_int (twisted_coef F A j t (snd u)) * C (fst u) j)" for t u
  have syz: "lf_value (g t) (syzygy F (r, k, l)) = 0"
    if t: "t < m" and r: "r < m" and k: "k < n" and l: "l < n" for t r k l
  proof -
    let ?x = "axis (\<rho> r) (1::real)" and ?z = "axis (\<rho> t) (1::real)"
    define a where "a i k = (of_int (coef F i r k) :: real)" for i k
    define a' where "a' j k = (of_int (twisted_coef F A j t k) :: real)" for j k
    have at: "(\<Sum>i<s. \<Sum>j<s. C i j * (cells_form \<rho> \<kappa> (F ! i) ?x b
        * cells_form \<rho> \<kappa> (F ! j) ?z (T b))) = 0" for b
      by (rule C)
    have one: "(\<Sum>i<s. \<Sum>j<s. C i j * (a i k * a' j k)) = 0" if "k < n" for k
      using at[of "axis (\<kappa> k) 1"] that r t by (simp add: first second a_def a'_def)
    have "(\<Sum>i<s. \<Sum>j<s. C i j * ((a i k + a i l) * (a' j k + a' j l))) = 0"
      using at[of "axis (\<kappa> k) 1 + axis (\<kappa> l) 1"] k l r t
      by (simp add: bilinear_radd[OF bil] linear_add[OF lin] first second a_def a'_def)
    moreover have "(\<Sum>i<s. \<Sum>j<s. C i j * ((a i k + a i l) * (a' j k + a' j l)))
        = (\<Sum>i<s. \<Sum>j<s. C i j * (a i k * a' j k)) + (\<Sum>i<s. \<Sum>j<s. C i j * (a i l * a' j l))
          + ((\<Sum>i<s. \<Sum>j<s. C i j * (a i k * a' j l)) + (\<Sum>i<s. \<Sum>j<s. C i j * (a i l * a' j k)))"
      by (simp add: distrib_left distrib_right sum.distrib add_ac)
    ultimately have mixed: "(\<Sum>i<s. \<Sum>j<s. C i j * (a i k * a' j l))
        + (\<Sum>i<s. \<Sum>j<s. C i j * (a i l * a' j k)) = 0"
      using one[OF k] one[OF l] by simp
    have half: "(\<Sum>i<s. a i k * g t (i, l)) = (\<Sum>i<s. \<Sum>j<s. C i j * (a i k * a' j l))" for k l
      by (simp add: g_def a'_def sum_distrib_left mult_ac)
    have "lf_value (g t) (syzygy F (r, k, l))
        = (\<Sum>i<s. a i k * g t (i, l)) + (\<Sum>i<s. a i l * g t (i, k))"
      unfolding syzygy_def prod.case lf_value_append lf_value_map sum_list_nonzero s_def a_def ..
    then show ?thesis
      using mixed by (simp only: half)
  qed
  have row: "lf_value (g t) L = 0" if t: "t < m" and L: "L \<in> set rws" for t L
  proof -
    obtain cs where cs: "cs \<in> set R" and L: "L = filter (\<lambda>t. snd t \<noteq> 0)
        (lf_comb (map (\<lambda>c. (fst c, syzygy F (snd c))) cs))"
      using L rws unfolding reduced_rows_def by auto
    have nz: "lf_value (g t) (filter (\<lambda>t. snd t \<noteq> 0) K) = lf_value (g t) K" for K
      unfolding lf_value_def by (rule sum_list_map_filter) simp
    have "lf_value (g t) (syzygy F (snd c)) = 0" if "c \<in> set cs" for c
    proof -
      obtain a r k l where c: "c = (a, r, k, l)"
        by (cases c)
      have "r < m \<and> k < n \<and> l < n"
        using R cs that unfolding syzygies_in_range_def c by blast
      then show ?thesis
        using syz[OF t] by (simp add: c)
    qed
    then show ?thesis
      unfolding L nz by (intro lf_value_comb) auto
  qed
  have "C i j = 0"
  proof -
    have "(\<lambda>u. C (fst u) (snd u)) (i, j) = 0"
    proof (rule elim_run_sound[OF run])
      fix L assume "L \<in> set (concat (equations F A m n rws))"
      then obtain t L' where t: "t < m" and L': "L' \<in> set rws"
        and L: "L = substitute (\<lambda>k. map (twisted_column F A t) [0..<n] ! k) L'"
        by (auto simp: equations_def Let_def)
      have "lf_value (\<lambda>u. C (fst u) (snd u)) L = lf_value (g t) L'"
        unfolding L
      proof (rule lf_value_substitute)
        show "columns_below n L'"
          using below L' by blast
        fix i k assume k: "k < n"
        have "(\<Sum>p\<leftarrow>twisted_column F A t k. of_int (snd p) * C i (fst p))
            = (\<Sum>p\<leftarrow>map (\<lambda>j. (j, twisted_coef F A j t k)) [0..<s]. of_int (snd p) * C i (fst p))"
          unfolding twisted_column_def s_def by (rule sum_list_map_filter) simp
        then show "g t (i, k) = (\<Sum>p\<leftarrow>map (twisted_column F A t) [0..<n] ! k.
            of_int (snd p) * (\<lambda>u. C (fst u) (snd u)) (i, fst p))"
          using k
          by (simp add: g_def o_def sum.distinct_set_conv_list[symmetric] atLeast0LessThan)
      qed
      then show "lf_value (\<lambda>u. C (fst u) (snd u)) L = 0"
        using row[OF t L'] by simp
    next
      show "C (fst v) (snd v) = 0" if "marked (replicate (length F) []) v" for v
        using that by (auto simp: marked_def)
      show "marked Z (i, j)"
        using all i j by simp
    qed
    then show ?thesis
      by simp
  qed
  then show "C i j = 0" .
qed

end
