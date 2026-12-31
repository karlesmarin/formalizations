(*  Title:      Bilinear_Basics.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Coordinates of real bilinear forms on real^'m x real^'n, linear combinations of bilinear
   forms, and two counting lemmas. These are the common ingredients of the two theories
   Bilinear_Squares_Cap and Bilinear_Zero_Point.
*)

section \<open>Coordinates and combinations of bilinear forms\<close>

theory Bilinear_Basics
  imports "Display_Reductions.Display_Reductions" "HOL-Library.Function_Algebras"
begin

subsection \<open>Combinations of bilinear forms\<close>

text \<open>The zero form is bilinear. Reason: this is the definition.\<close>

lemma bilinear_zero_form: "bilinear (\<lambda>(x :: 'a::real_vector) (y :: 'b::real_vector). (0 :: real))"
  by (auto simp: bilinear_def intro!: linearI)

text \<open>A linear combination of bilinear forms is bilinear. Reason: with one argument fixed, it is a combination of linear functions of the other.\<close>

lemma bilinear_sum_combination:
  fixes f :: "'i \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes f: "\<And>i. i \<in> I \<Longrightarrow> bilinear (f i)"
  shows "bilinear (\<lambda>x y. \<Sum>i\<in>I. c i * f i x y)"
proof -
  have lx: "linear (\<lambda>y. f i x y)" if "i \<in> I" for i x
    using f[OF that] by (auto simp: bilinear_def)
  have ly: "linear (\<lambda>x. f i x y)" if "i \<in> I" for i y
    using f[OF that] by (auto simp: bilinear_def)
  have "linear (\<lambda>y. \<Sum>i\<in>I. c i *\<^sub>R f i x y)" for x
  proof (rule linear_compose_sum, rule ballI)
    fix i assume iI: "i \<in> I"
    show "linear (\<lambda>y. c i *\<^sub>R f i x y)"
      by (rule linear_compose_scale_right[OF lx[OF iI]])
  qed
  moreover have "linear (\<lambda>x. \<Sum>i\<in>I. c i *\<^sub>R f i x y)" for y
  proof (rule linear_compose_sum, rule ballI)
    fix i assume iI: "i \<in> I"
    show "linear (\<lambda>x. c i *\<^sub>R f i x y)"
      by (rule linear_compose_scale_right[OF ly[OF iI]])
  qed
  ultimately show ?thesis
    unfolding bilinear_def by simp
qed

text \<open>A sum of functions is evaluated term by term. Reason: addition of functions is pointwise.\<close>

lemma sum_of_functions_apply:
  fixes F :: "'i \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real"
  shows "(\<Sum>i\<in>I. F i) x y = (\<Sum>i\<in>I. F i x y)"
  by (induction I rule: infinite_finite_induct) (simp_all add: plus_fun_def zero_fun_def)

subsection \<open>Coordinates of a bilinear form\<close>

text \<open>A bilinear form is given by its values on pairs of unit vectors. Reason: expand first \<open>x\<close> and then \<open>y\<close> in the unit vectors.\<close>

lemma bilinear_expand:
  fixes l :: "real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes l: "bilinear l"
  shows "l x y = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. l (axis a 1) (axis b 1) * (x $ a * y $ b))"
proof -
  have lx: "linear (\<lambda>x. l x z)" for z
    using l by (auto simp: bilinear_def)
  have ly: "linear (\<lambda>y. l w y)" for w
    using l by (auto simp: bilinear_def)
  have ex: "(\<Sum>a\<in>UNIV. (x $ a) *\<^sub>R axis a (1::real)) = x" for x :: "real^'m"
    using basis_expansion[of x] by (simp add: scalar_mult_eq_scaleR)
  have ey: "(\<Sum>b\<in>UNIV. (y $ b) *\<^sub>R axis b (1::real)) = y" for y :: "real^'n"
    using basis_expansion[of y] by (simp add: scalar_mult_eq_scaleR)
  have 1: "l x z = (\<Sum>a\<in>UNIV. x $ a * l (axis a 1) z)" for z
  proof -
    have "l x z = l (\<Sum>a\<in>UNIV. (x $ a) *\<^sub>R axis a (1::real)) z"
      using ex by simp
    also have "\<dots> = (\<Sum>a\<in>UNIV. x $ a * l (axis a 1) z)"
      by (simp add: linear_sum[OF lx[of z]] linear_cmul[OF lx[of z]])
    finally show ?thesis .
  qed
  have 2: "l w y = (\<Sum>b\<in>UNIV. y $ b * l w (axis b 1))" for w
  proof -
    have "l w y = l w (\<Sum>b\<in>UNIV. (y $ b) *\<^sub>R axis b (1::real))"
      using ey by simp
    also have "\<dots> = (\<Sum>b\<in>UNIV. y $ b * l w (axis b 1))"
      by (simp add: linear_sum[OF ly[of w]] linear_cmul[OF ly[of w]])
    finally show ?thesis .
  qed
  show ?thesis
    unfolding 1[of y] by (simp add: 2 sum_distrib_left mult_ac)
qed

text \<open>The same expansion as one sum over the pairs of coordinates. Reason: a double sum is a sum over the product.\<close>

lemma bilinear_expand_pairs:
  fixes l :: "real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes l: "bilinear l"
  shows "l x y = (\<Sum>q\<in>(UNIV :: ('m \<times> 'n) set). l (axis (fst q) 1) (axis (snd q) 1) * (x $ fst q * y $ snd q))"
proof -
  have e: "l x y = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. l (axis a 1) (axis b 1) * (x $ a * y $ b))"
    by (rule bilinear_expand[OF l])
  have pairs: "(\<Sum>a\<in>(UNIV :: 'm set). \<Sum>b\<in>(UNIV :: 'n set). l (axis a 1) (axis b 1) * (x $ a * y $ b))
      = (\<Sum>q\<in>(UNIV :: ('m \<times> 'n) set). l (axis (fst q) 1) (axis (snd q) 1) * (x $ fst q * y $ snd q))"
    by (simp add: sum.cartesian_product case_prod_unfold)
  show ?thesis
    by (rule trans[OF e pairs])
qed

subsection \<open>Counting pairs\<close>

text \<open>There are \<open>s * (s + 1) / 2\<close> pairs \<open>i \<le> j\<close> below \<open>s\<close>. Reason: passing from \<open>s\<close> to \<open>s + 1\<close> adds the \<open>s + 1\<close> pairs whose second entry is \<open>s\<close>.\<close>

lemma card_ordered_pairs:
  "card {(i, j). i \<le> j \<and> j < s} * 2 = s * (s + 1)"
proof (induction s)
  case 0
  then show ?case
    by simp
next
  case (Suc s)
  have fin: "finite {(i, j). i \<le> j \<and> j < s}"
    by (rule finite_subset[of _ "{..<s} \<times> {..<s}"]) auto
  have eq: "{(i, j). i \<le> j \<and> j < Suc s} = {(i, j). i \<le> j \<and> j < s} \<union> (\<lambda>i. (i, s)) ` {..s}"
    by (auto simp: less_Suc_eq image_iff)
  have disj: "{(i, j). i \<le> j \<and> j < s} \<inter> (\<lambda>i. (i, s)) ` {..s} = {}"
    by auto
  have img: "card ((\<lambda>i. (i, s)) ` {..s}) = s + 1"
    by (simp add: card_image inj_on_def)
  have "card {(i, j). i \<le> j \<and> j < Suc s}
      = card {(i, j). i \<le> j \<and> j < s} + card ((\<lambda>i. (i, s)) ` {..s})"
    unfolding eq by (rule card_Un_disjoint[OF fin finite_imageI[OF finite_atMost] disj])
  then have "card {(i, j). i \<le> j \<and> j < Suc s} = card {(i, j). i \<le> j \<and> j < s} + (s + 1)"
    using img by simp
  then show ?case
    using Suc.IH by (simp add: algebra_simps)
qed

text \<open>The same bound for the pairs of elements of a finite type, ordered by a numbering \<open>h\<close>. Reason: the numbering sends them injectively to the pairs of the previous lemma.\<close>

lemma card_ordered_pairs_le:
  fixes h :: "'a::finite \<Rightarrow> nat"
  assumes bij: "bij_betw h UNIV {0..<CARD('a)}"
  shows "card {(a, c). h a \<le> h c} * 2 \<le> CARD('a) * (CARD('a) + 1)"
proof -
  define f where "f = (\<lambda>(a, c). (h a, h c))"
  define S where "S = {(a, c). h a \<le> h c}"
  define T where "T = {(i, j). i \<le> j \<and> j < CARD('a)}"
  have hinj: "h a = h a' \<Longrightarrow> a = a'" for a a'
    using bij_betw_imp_inj_on[OF bij] by (auto dest: inj_onD)
  have inj: "inj_on f S"
  proof (rule inj_onI)
    fix u v assume "u \<in> S" "v \<in> S" "f u = f v"
    then show "u = v"
      using hinj by (cases u, cases v) (auto simp: f_def)
  qed
  have sub: "f ` S \<subseteq> T"
  proof
    fix z assume "z \<in> f ` S"
    then obtain a c where z: "z = (h a, h c)" and "h a \<le> h c"
      by (auto simp: f_def S_def)
    moreover have "h c < CARD('a)"
      using bij_betwE[OF bij] by auto
    ultimately show "z \<in> T"
      by (auto simp: T_def)
  qed
  have fin: "finite T"
    unfolding T_def by (rule finite_subset[of _ "{..<CARD('a)} \<times> {..<CARD('a)}"]) auto
  have "card S \<le> card T"
    by (rule card_inj_on_le[OF inj sub fin])
  moreover have "card T * 2 = CARD('a) * (CARD('a) + 1)"
    unfolding T_def by (rule card_ordered_pairs)
  ultimately show ?thesis
    unfolding S_def by simp
qed

end
