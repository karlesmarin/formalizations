(*  Title:      Display_Reductions.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Two ways of shortening a sum of squares of bilinear forms. If a sum of squares cannot be
   written with fewer squares, then no sub-sum of it can. If the pairwise products of the forms
   are linearly dependent, then one square can be saved.
*)

section \<open>Shortening sums of squares of bilinear forms\<close>

theory Display_Reductions
  imports "HOL-Analysis.Analysis"
begin

subsection \<open>Heredity of minimality\<close>

theorem bilinear_squares_minimal_subfamily:
  fixes f g :: "nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes f: "\<And>k. k < s \<Longrightarrow> bilinear (f k)"
    and minimal: "\<And>r' h. (\<And>t. t < r' \<Longrightarrow> bilinear (h t)) \<Longrightarrow>
        (\<And>x y. (\<Sum>t<r'. (h t x y)\<^sup>2) = (\<Sum>k<s. (f k x y)\<^sup>2)) \<Longrightarrow> s \<le> r'"
    and S: "S \<subseteq> {..<s}"
    and g: "\<And>t. t < r \<Longrightarrow> bilinear (g t)"
    and eq: "\<And>x y. (\<Sum>t<r. (g t x y)\<^sup>2) = (\<Sum>k\<in>S. (f k x y)\<^sup>2)"
  shows "card S \<le> r"
proof -
  define R where "R = {..<s} - S"
  have finR: "finite R" and finS: "finite S"
    using S finite_subset by (auto simp: R_def)
  obtain e where e: "bij_betw e {0..<card R} R"
    using ex_bij_betw_nat_finite[OF finR] by blast
  define h where "h t = (if t < r then g t else f (e (t - r)))" for t
  have eR: "e i < s" if "i < card R" for i
    using bij_betwE[OF e] that by (auto simp: R_def)
  have "s \<le> r + card R"
  proof (rule minimal[where h = h])
    show "bilinear (h t)" if "t < r + card R" for t
      using g f eR[where i = "t - r"] that by (auto simp: h_def)
    show "(\<Sum>t<r + card R. (h t x y)\<^sup>2) = (\<Sum>k<s. (f k x y)\<^sup>2)" for x y
    proof -
      have split: "(\<Sum>t<r + n. (h t x y)\<^sup>2) = (\<Sum>t<r. (h t x y)\<^sup>2) + (\<Sum>i<n. (h (r + i) x y)\<^sup>2)" for n
        by (induction n) simp_all
      have first: "(\<Sum>t<r. (h t x y)\<^sup>2) = (\<Sum>k\<in>S. (f k x y)\<^sup>2)"
        unfolding eq[symmetric] by (rule sum.cong) (simp_all add: h_def)
      have "(\<Sum>i<card R. (h (r + i) x y)\<^sup>2) = (\<Sum>i\<in>{0..<card R}. (f (e i) x y)\<^sup>2)"
        by (rule sum.cong) (auto simp: h_def)
      also have "\<dots> = (\<Sum>k\<in>R. (f k x y)\<^sup>2)"
        by (rule sum.reindex_bij_betw[OF e])
      finally have second: "(\<Sum>i<card R. (h (r + i) x y)\<^sup>2) = (\<Sum>k\<in>R. (f k x y)\<^sup>2)" .
      have all: "(\<Sum>k<s. (f k x y)\<^sup>2) = (\<Sum>k\<in>R. (f k x y)\<^sup>2) + (\<Sum>k\<in>S. (f k x y)\<^sup>2)"
        unfolding R_def by (rule sum.subset_diff[OF S finite_lessThan])
      have "(\<Sum>t<r + card R. (h t x y)\<^sup>2) = (\<Sum>k\<in>S. (f k x y)\<^sup>2) + (\<Sum>k\<in>R. (f k x y)\<^sup>2)"
        using split[where n = "card R"] first second by linarith
      then show ?thesis
        using all by linarith
    qed
  qed
  moreover have "card R = s - card S"
    unfolding R_def using card_Diff_subset[OF finS S] by simp
  moreover have "card S \<le> s"
    using card_mono[OF finite_lessThan S] by simp
  ultimately show ?thesis
    by linarith
qed

subsection \<open>Positive semidefinite forms as sums of squares\<close>

text \<open>Completing the square one variable at a time.\<close>

lemma semidefinite_form_sum_squares:
  fixes B :: "'k \<Rightarrow> 'k \<Rightarrow> real"
  assumes "finite J"
    and "\<And>i j. B i j = B j i"
    and "\<And>v. 0 \<le> (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j)"
  shows "\<exists>c :: nat \<Rightarrow> 'k \<Rightarrow> real.
    \<forall>v. (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j) = (\<Sum>t<card J. (\<Sum>i\<in>J. c t i * v i)\<^sup>2)"
  using assms
proof (induction J arbitrary: B rule: finite_induct)
  case empty
  show ?case
    by simp
next
  case (insert p J)
  define L where "L v = (\<Sum>j\<in>J. B p j * v j)" for v
  define F where "F B' v = (\<Sum>i\<in>J. \<Sum>j\<in>J. B' i j * v i * v j)" for B' :: "'k \<Rightarrow> 'k \<Rightarrow> real" and v
  have expand: "(\<Sum>i\<in>insert p J. \<Sum>j\<in>insert p J. B i j * v i * v j)
      = B p p * (v p)\<^sup>2 + 2 * v p * L v + F B v" for v
  proof -
    have col: "(\<Sum>i\<in>J. B i p * v i * v p) = v p * L v"
      unfolding L_def sum_distrib_left
      by (rule sum.cong[OF refl]) (simp add: insert.prems(1)[where j = p] mult_ac)
    have row: "(\<Sum>j\<in>J. B p j * v p * v j) = v p * L v"
      unfolding L_def sum_distrib_left by (rule sum.cong[OF refl]) (simp add: mult_ac)
    show ?thesis
      using insert.hyps
      by (simp add: sum.distrib col row F_def power2_eq_square)
  qed
  have Lupd: "L (v(p := a)) = L v" "F B' (v(p := a)) = F B' v" for v a B'
    unfolding L_def F_def using insert.hyps by (auto intro!: sum.cong)
  have nonneg: "0 \<le> B p p * a\<^sup>2 + 2 * a * L v + F B v" for v a
    using insert.prems(2)[where v = "v(p := a)"] unfolding expand Lupd fun_upd_same .
  have pp: "0 \<le> B p p"
    using nonneg[where a = 1 and v = "\<lambda>_. 0"] by (simp add: L_def F_def)
  show ?case
  proof (cases "B p p = 0")
    case True
    have L0: "L v = 0" for v
    proof (rule ccontr)
      assume ne: "L v \<noteq> 0"
      define a where "a = - (F B v + 1) / (2 * L v)"
      have "2 * a * L v = - (F B v + 1)"
        using ne by (simp add: a_def)
      then show False
        using nonneg[where a = a and v = v] True by simp
    qed
    have "0 \<le> (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j)" for v
      using nonneg[where a = 0 and v = v] by (simp add: F_def)
    from insert.IH[OF insert.prems(1) this]
    obtain c where c: "\<And>v. F B v = (\<Sum>t<card J. (\<Sum>i\<in>J. c t i * v i)\<^sup>2)"
      unfolding F_def by blast
    define c' where "c' t i = (if t < card J \<and> i \<in> J then c t i else 0)" for t i
    have "(\<Sum>i\<in>insert p J. \<Sum>j\<in>insert p J. B i j * v i * v j)
        = (\<Sum>t<card (insert p J). (\<Sum>i\<in>insert p J. c' t i * v i)\<^sup>2)" for v
    proof -
      have inner: "(\<Sum>i\<in>insert p J. c' t i * v i) = (\<Sum>i\<in>J. c t i * v i)" if "t < card J" for t
        using insert.hyps that by (auto simp: c'_def intro!: sum.cong)
      have last: "(\<Sum>i\<in>insert p J. c' (card J) i * v i) = 0"
        by (simp add: c'_def)
      have "(\<Sum>t<card J. (\<Sum>i\<in>insert p J. c' t i * v i)\<^sup>2) = F B v"
        unfolding c by (rule sum.cong) (simp_all add: inner)
      then show ?thesis
        unfolding expand using True L0 insert.hyps last by simp
    qed
    then show ?thesis
      by blast
  next
    case False
    then have pos: "0 < B p p"
      using pp by simp
    define B' where "B' i j = B i j - B p i * B p j / B p p" for i j
    have sym': "B' i j = B' j i" for i j
      unfolding B'_def by (simp add: insert.prems(1)[where i = i and j = j] mult.commute)
    have F': "F B' v = F B v - (L v)\<^sup>2 / B p p" for v
    proof -
      have "(L v)\<^sup>2 = (\<Sum>i\<in>J. \<Sum>j\<in>J. (B p i * v i) * (B p j * v j))"
        unfolding L_def power2_eq_square by (rule sum_product)
      then show ?thesis
        unfolding F_def B'_def
        by (simp add: left_diff_distrib right_diff_distrib sum_subtractf sum_divide_distrib mult_ac)
    qed
    have "0 \<le> (\<Sum>i\<in>J. \<Sum>j\<in>J. B' i j * v i * v j)" for v
    proof -
      have "B p p * (- L v / B p p)\<^sup>2 + 2 * (- L v / B p p) * L v = - ((L v)\<^sup>2 / B p p)"
        using False by (simp add: power2_eq_square field_simps)
      then have "0 \<le> F B' v"
        using nonneg[where a = "- L v / B p p" and v = v] unfolding F' by linarith
      then show ?thesis
        by (simp add: F_def)
    qed
    from insert.IH[OF sym' this]
    obtain c where c: "\<And>v. F B' v = (\<Sum>t<card J. (\<Sum>i\<in>J. c t i * v i)\<^sup>2)"
      unfolding F_def by blast
    define c' where "c' t i =
      (if t < card J then (if i \<in> J then c t i else 0)
       else (if i = p then B p p else B p i) / sqrt (B p p))" for t i
    have "(\<Sum>i\<in>insert p J. \<Sum>j\<in>insert p J. B i j * v i * v j)
        = (\<Sum>t<card (insert p J). (\<Sum>i\<in>insert p J. c' t i * v i)\<^sup>2)" for v
    proof -
      have inner: "(\<Sum>i\<in>insert p J. c' t i * v i) = (\<Sum>i\<in>J. c t i * v i)" if "t < card J" for t
        using insert.hyps that by (auto simp: c'_def intro!: sum.cong)
      have "(\<Sum>i\<in>J. c' (card J) i * v i) = L v / sqrt (B p p)"
        unfolding L_def sum_divide_distrib using insert.hyps
        by (auto simp: c'_def intro!: sum.cong)
      then have "(\<Sum>i\<in>insert p J. c' (card J) i * v i) = (B p p * v p + L v) / sqrt (B p p)"
        using insert.hyps by (simp add: c'_def add_divide_distrib)
      then have last: "(\<Sum>i\<in>insert p J. c' (card J) i * v i)\<^sup>2 = (B p p * v p + L v)\<^sup>2 / B p p"
        using pos by (simp add: power_divide)
      have "(\<Sum>t<card J. (\<Sum>i\<in>insert p J. c' t i * v i)\<^sup>2) = F B' v"
        unfolding c by (rule sum.cong) (simp_all add: inner)
      moreover have "(B p p * v p + L v)\<^sup>2 / B p p = B p p * (v p)\<^sup>2 + 2 * v p * L v + (L v)\<^sup>2 / B p p"
        using False by (simp add: power2_eq_square field_simps)
      ultimately show ?thesis
        unfolding expand using insert.hyps last F' by simp
    qed
    then show ?thesis
      by blast
  qed
qed

subsection \<open>One quadratic relation saves one square\<close>

text \<open>If real numbers \<open>v i\<close> satisfy a fixed nontrivial quadratic relation, the sum of their squares
  is a sum of one square fewer of fixed linear combinations of them. The matrix of the relation has a
  unit vector at which the absolute value of its quadratic form is largest; the corresponding shifted
  form is positive semidefinite and degenerate. This is essentially known: compare Lemma 4.4 of
  Blekherman, Dunbar and Zhou, arXiv:2612.06574.\<close>

theorem sum_squares_one_quadratic_relation:
  fixes A :: "'k::finite \<Rightarrow> 'k \<Rightarrow> real"
  assumes sym: "\<And>i j. A i j = A j i" and nz: "A i0 j0 \<noteq> 0"
  shows "\<exists>T :: nat \<Rightarrow> 'k \<Rightarrow> real. \<forall>v. (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i j * v i * v j) = 0 \<longrightarrow>
    (\<Sum>i\<in>UNIV. (v i)\<^sup>2) = (\<Sum>t<CARD('k) - 1. (\<Sum>i\<in>UNIV. T t i * v i)\<^sup>2)"
proof -
  define q where "q v = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i j * v i * v j)" for v :: "'k \<Rightarrow> real"
  define N where "N v = (\<Sum>i\<in>UNIV. (v i)\<^sup>2)" for v :: "'k \<Rightarrow> real"
  have q_scale: "q (\<lambda>i. a * v i) = a\<^sup>2 * q v" for a v
    unfolding q_def by (simp add: sum_distrib_left power2_eq_square mult_ac)
  have N_scale: "N (\<lambda>i. a * v i) = a\<^sup>2 * N v" for a v
    unfolding N_def by (simp add: sum_distrib_left power_mult_distrib)
  have N0: "0 \<le> N v" for v
    unfolding N_def by (simp add: sum_nonneg)
  have N_zero: "v i = 0" if "N v = 0" for v i
    using that unfolding N_def by (simp add: sum_nonneg_eq_0_iff)
  have N_vec: "N (($) u) = (norm u)\<^sup>2" for u :: "real^'k"
    unfolding N_def power2_norm_eq_inner inner_vec_def by (simp add: power2_eq_square)
  have cont: "continuous_on (sphere (0 :: real^'k) 1) (\<lambda>u. \<bar>q (($) u)\<bar>)"
    unfolding q_def by (intro continuous_intros)
  have "(axis i0 1 :: real^'k) \<in> sphere 0 1"
    by (simp add: norm_axis_1)
  then have ne: "sphere (0 :: real^'k) 1 \<noteq> {}"
    by blast
  obtain u0 :: "real^'k" where u0: "u0 \<in> sphere 0 1"
    and max: "\<forall>u \<in> sphere 0 1. \<bar>q (($) u)\<bar> \<le> \<bar>q (($) u0)\<bar>"
    using continuous_attains_sup[OF compact_sphere ne cont] by blast
  define m where "m = \<bar>q (($) u0)\<bar>"
  define w where "w = ($) u0"
  define \<sigma> :: real where "\<sigma> = (if 0 \<le> q w then 1 else - 1)"
  have Nw: "N w = 1"
    unfolding w_def N_vec using u0 by simp
  have bound: "\<bar>q v\<bar> \<le> m * N v" for v
  proof (cases "N v = 0")
    case True
    then have "v = (\<lambda>i. 0)"
      using N_zero by blast
    then show ?thesis
      by (simp add: q_def N_def)
  next
    case False
    then have pos: "0 < N v"
      using N0[where v = v] by simp
    define a where "a = inverse (sqrt (N v))"
    have a2: "a\<^sup>2 = inverse (N v)"
      unfolding a_def using pos by (simp add: power_inverse)
    define u :: "real^'k" where "u = (\<chi> i. a * v i)"
    have u: "($) u = (\<lambda>i. a * v i)"
      by (simp add: u_def fun_eq_iff)
    have "(norm u)\<^sup>2 = 1"
      unfolding N_vec[symmetric] u N_scale a2 using pos by simp
    then have "u \<in> sphere 0 1"
      using norm_ge_zero[where x = u] by (auto simp: power2_eq_1_iff)
    then have "\<bar>q (($) u)\<bar> \<le> m"
      using max unfolding m_def by blast
    then have "\<bar>q v\<bar> / N v \<le> m"
      unfolding u q_scale a2 using pos by (simp add: abs_mult divide_inverse mult.commute)
    then show ?thesis
      using pos by (simp add: pos_divide_le_eq)
  qed
  have "0 < m"
  proof (rule ccontr)
    assume "\<not> 0 < m"
    then have "m = 0"
      by (simp add: m_def)
    then have q0: "q v = 0" for v
      using bound[where v = v] by simp
    define d :: "'k \<Rightarrow> 'k \<Rightarrow> real" where "d a i = (if i = a then 1 else 0)" for a i
    have pick: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i j * d a i * d b j) = A a b" for a b
    proof -
      have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i j * d a i * d b j)
          = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if j = b then (if i = a then A a b else 0) else 0)"
        by (intro sum.cong refl) (simp add: d_def)
      then show ?thesis
        by simp
    qed
    have "q (\<lambda>i. d i0 i + d j0 i) = A i0 i0 + A i0 j0 + A j0 i0 + A j0 j0"
      unfolding q_def by (simp add: distrib_left distrib_right sum.distrib pick)
    moreover have "q (d a) = A a a" for a
      unfolding q_def by (rule pick)
    ultimately show False
      using q0 sym[where i = j0 and j = i0] nz by simp
  qed
  define B where "B i j = (if i = j then m else 0) - \<sigma> * A i j" for i j
  define P where "P v = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. B i j * v i * v j)" for v
  have Bsym: "B i j = B j i" for i j
    unfolding B_def by (simp add: sym[where i = i and j = j])
  have P_eq: "P v = m * N v - \<sigma> * q v" for v
  proof -
    have "P v = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (if j = i then m * (v i)\<^sup>2 else 0) - \<sigma> * (A i j * v i * v j))"
      unfolding P_def B_def by (intro sum.cong refl) (simp add: power2_eq_square algebra_simps)
    then show ?thesis
      unfolding N_def q_def by (simp add: sum_subtractf sum_distrib_left)
  qed
  have P0: "0 \<le> P v" for v
  proof -
    have "\<sigma> * q v \<le> \<bar>q v\<bar>"
      by (cases "0 \<le> q w") (simp_all add: \<sigma>_def)
    then show ?thesis
      using bound[where v = v] unfolding P_eq by linarith
  qed
  have Pw: "P w = 0"
    unfolding P_eq Nw by (simp add: m_def w_def \<sigma>_def)
  define R where "R v = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. B i j * w i * v j)" for v
  have cross: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. B i j * v i * w j) = R v" for v
    unfolding R_def
    by (subst sum.swap) (intro sum.cong refl, simp add: Bsym mult_ac)
  have P_shift: "P (\<lambda>i. v i + a * w i) = P v + 2 * a * R v" for v a
  proof -
    have "P (\<lambda>i. v i + a * w i) = P v + a * (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. B i j * v i * w j)
        + a * R v + a\<^sup>2 * P w"
      unfolding P_def R_def
      by (simp add: algebra_simps sum.distrib sum_distrib_left power2_eq_square)
    then show ?thesis
      unfolding cross Pw by simp
  qed
  have R0: "R v = 0" for v
  proof (rule ccontr)
    assume ne: "R v \<noteq> 0"
    define a where "a = - R v / (P v + 1)"
    have pos: "0 < P v + 1"
      using P0[where v = v] by simp
    have "P (\<lambda>i. w i + a * v i) = P w + a * R v
        + a * (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. B i j * v i * w j) + a\<^sup>2 * P v"
      unfolding P_def R_def
      by (simp add: algebra_simps sum.distrib sum_distrib_left power2_eq_square)
    then have "P (\<lambda>i. w i + a * v i) = 2 * a * R v + a\<^sup>2 * P v"
      unfolding cross Pw by simp
    then have "0 \<le> 2 * a * R v + a\<^sup>2 * P v"
      using P0[where v = "\<lambda>i. w i + a * v i"] by simp
    moreover have "2 * a * R v + a\<^sup>2 * P v = - ((R v)\<^sup>2 * (P v + 2)) / (P v + 1)\<^sup>2"
    proof -
      define d where "d = P v + 1"
      have d: "d \<noteq> 0" "P v = d - 1"
        using pos by (auto simp: d_def)
      show ?thesis
        unfolding a_def d_def[symmetric] unfolding d(2)
        using d(1) by (simp add: power2_eq_square field_simps)
    qed
    moreover have "0 < (R v)\<^sup>2 * (P v + 2) / (P v + 1)\<^sup>2"
      using ne P0[where v = v] pos by (intro divide_pos_pos mult_pos_pos) auto
    ultimately show False
      by simp
  qed
  obtain p where p: "w p \<noteq> 0"
  proof -
    have "\<exists>p. w p \<noteq> 0"
    proof (rule ccontr)
      assume "\<nexists>p. w p \<noteq> 0"
      then have "N w = 0"
        by (simp add: N_def)
      then show False
        using Nw by simp
    qed
    then show thesis
      using that by blast
  qed
  define J where "J = UNIV - {p}"
  have restrict: "P v = (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j)" if "v p = 0" for v
  proof -
    have "(\<Sum>j\<in>UNIV. B i j * v i * v j) = (\<Sum>j\<in>J. B i j * v i * v j)" for i
      unfolding J_def by (rule sum.mono_neutral_right) (auto simp: that)
    then have "P v = (\<Sum>i\<in>UNIV. \<Sum>j\<in>J. B i j * v i * v j)"
      unfolding P_def by simp
    also have "\<dots> = (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j)"
      unfolding J_def by (rule sum.mono_neutral_right) (auto simp: that)
    finally show ?thesis .
  qed
  have "0 \<le> (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j)" for v
  proof -
    have "P (v(p := 0)) = (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j)"
      by (subst restrict) (auto simp: J_def intro!: sum.cong)
    then show ?thesis
      using P0[where v = "v(p := 0)"] by simp
  qed
  moreover have "finite J"
    by simp
  ultimately obtain c where c:
    "\<And>v. (\<Sum>i\<in>J. \<Sum>j\<in>J. B i j * v i * v j) = (\<Sum>t<card J. (\<Sum>i\<in>J. c t i * v i)\<^sup>2)"
    using semidefinite_form_sum_squares[where B = B and J = J, OF _ Bsym] by blast
  have cardJ: "card J = CARD('k) - 1"
    unfolding J_def by (simp add: card_Diff_singleton)
  define T where "T t i = ((if i \<in> J then c t i else 0)
      - (if i = p then (\<Sum>j\<in>J. c t j * w j) / w p else 0)) / sqrt m" for t i
  have T: "(\<Sum>i\<in>UNIV. T t i * v i) = (\<Sum>i\<in>J. c t i * (v i - v p / w p * w i)) / sqrt m" for t v
  proof -
    define s where "s = (\<Sum>j\<in>J. c t j * w j)"
    have first: "(\<Sum>i\<in>UNIV. (if i \<in> J then c t i else 0) * v i) = (\<Sum>i\<in>J. c t i * v i)"
      by (rule sum.mono_neutral_cong_right) auto
    have "(\<Sum>i\<in>UNIV. (if i = p then s / w p else 0) * v i)
        = (\<Sum>i\<in>UNIV. if i = p then s / w p * v p else 0)"
      by (rule sum.cong) auto
    then have second: "(\<Sum>i\<in>UNIV. (if i = p then s / w p else 0) * v i) = s / w p * v p"
      by simp
    have "(\<Sum>i\<in>UNIV. T t i * v i) = ((\<Sum>i\<in>UNIV. (if i \<in> J then c t i else 0) * v i)
        - (\<Sum>i\<in>UNIV. (if i = p then s / w p else 0) * v i)) / sqrt m"
      unfolding sum_subtractf[symmetric] sum_divide_distrib T_def s_def[symmetric]
      by (intro sum.cong refl) (simp add: left_diff_distrib)
    also have "\<dots> = ((\<Sum>i\<in>J. c t i * v i) - s / w p * v p) / sqrt m"
      unfolding first second ..
    also have "s / w p * v p = (\<Sum>i\<in>J. c t i * (v p / w p * w i))"
      unfolding s_def sum_divide_distrib sum_distrib_right
      by (rule sum.cong) (simp_all add: field_simps)
    finally show ?thesis
      by (simp add: right_diff_distrib sum_subtractf)
  qed
  have "N v = (\<Sum>t<CARD('k) - 1. (\<Sum>i\<in>UNIV. T t i * v i)\<^sup>2)" if "q v = 0" for v
  proof -
    define v' where "v' i = v i - v p / w p * w i" for i
    have v'p: "v' p = 0"
      using p by (simp add: v'_def)
    have v'_shift: "v' = (\<lambda>i. v i + (- (v p / w p)) * w i)"
      by (simp add: v'_def fun_eq_iff)
    have "P v' = P v"
      unfolding v'_shift P_shift R0 by simp
    then have "m * N v = (\<Sum>t<card J. (\<Sum>i\<in>J. c t i * v' i)\<^sup>2)"
      using that c[where v = v'] restrict[where v = v', OF v'p] P_eq[where v = v] by simp
    then have "N v = (\<Sum>t<card J. (\<Sum>i\<in>J. c t i * v' i)\<^sup>2) / m"
      using \<open>0 < m\<close> by (simp add: field_simps)
    also have "\<dots> = (\<Sum>t<card J. (\<Sum>i\<in>UNIV. T t i * v i)\<^sup>2)"
    proof -
      have "(\<Sum>i\<in>UNIV. T t i * v i)\<^sup>2 = (\<Sum>i\<in>J. c t i * v' i)\<^sup>2 / m" for t
        unfolding T v'_def[symmetric] using \<open>0 < m\<close> by (simp add: power_divide)
      then show ?thesis
        by (simp add: sum_divide_distrib)
    qed
    finally show ?thesis
      unfolding cardJ .
  qed
  then show ?thesis
    unfolding q_def N_def by blast
qed

theorem bilinear_squares_dependent_products:
  fixes l :: "'k::{finite,linorder} \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes l: "\<And>i. bilinear (l i)"
    and dep: "\<And>x y. (\<Sum>(i, j) | i \<le> j. c i j * (l i x y * l j x y)) = 0"
    and le: "i0 \<le> j0" and nz: "c i0 j0 \<noteq> 0"
  shows "\<exists>g :: nat \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<CARD('k) - 1. (g t x y)\<^sup>2) = (\<Sum>i\<in>UNIV. (l i x y)\<^sup>2))"
proof -
  define C where "C i j = (if i \<le> j then c i j else 0)" for i j
  define A where "A i j = (C i j + C j i) / 2" for i j
  have sym: "A i j = A j i" for i j
    by (simp add: A_def add.commute)
  have nzA: "A i0 j0 \<noteq> 0"
    using le nz by (cases "i0 = j0") (simp_all add: A_def C_def)
  obtain T where T: "\<And>v. (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i j * v i * v j) = 0 \<Longrightarrow>
      (\<Sum>i\<in>UNIV. (v i)\<^sup>2) = (\<Sum>t<CARD('k) - 1. (\<Sum>i\<in>UNIV. T t i * v i)\<^sup>2)"
    using sum_squares_one_quadratic_relation[where A = A, OF sym nzA] by blast
  have rel: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i j * l i x y * l j x y) = 0" for x y
  proof -
    let ?S = "\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. C i j * (l i x y * l j x y)"
    have swap: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. C j i * (l i x y * l j x y)) = ?S"
      by (subst sum.swap) (simp add: mult.commute)
    have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i j * l i x y * l j x y) =
        (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (C i j * (l i x y * l j x y) + C j i * (l i x y * l j x y)) / 2)"
      by (intro sum.cong refl) (simp add: A_def add_divide_distrib distrib_right mult.assoc)
    also have "\<dots> = ((\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. C i j * (l i x y * l j x y))
        + (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. C j i * (l i x y * l j x y))) / 2"
      by (simp only: sum_divide_distrib[symmetric] sum.distrib)
    also have "\<dots> = ?S"
      unfolding swap by simp
    also have "\<dots> = (\<Sum>(i, j)\<in>UNIV. C i j * (l i x y * l j x y))"
      by (simp add: sum.cartesian_product)
    also have "\<dots> = (\<Sum>(i, j) | i \<le> j. c i j * (l i x y * l j x y))"
      by (rule sum.mono_neutral_cong_right) (auto simp: C_def split: if_splits)
    finally show ?thesis
      using dep by simp
  qed
  define g where "g t x y = (\<Sum>i\<in>UNIV. T t i * l i x y)" for t x y
  have "bilinear (g t)" for t
  proof -
    have lx: "linear (\<lambda>y. l i x y)" and ly: "linear (\<lambda>x. l i x y)" for i x y
      using l[where i = i] by (auto simp: bilinear_def)
    have "linear (\<lambda>y. \<Sum>i\<in>UNIV. T t i *\<^sub>R l i x y)" for x
      by (intro linear_compose_sum ballI linear_compose_scale_right lx)
    moreover have "linear (\<lambda>x. \<Sum>i\<in>UNIV. T t i *\<^sub>R l i x y)" for y
      by (intro linear_compose_sum ballI linear_compose_scale_right ly)
    ultimately show ?thesis
      unfolding bilinear_def g_def by simp
  qed
  moreover have "(\<Sum>t<CARD('k) - 1. (g t x y)\<^sup>2) = (\<Sum>i\<in>UNIV. (l i x y)\<^sup>2)" for x y
    unfolding g_def using T[OF rel] by simp
  ultimately show ?thesis
    by blast
qed

end
