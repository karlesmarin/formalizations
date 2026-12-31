(*  Title:      Bilinear_Zero_Point.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   If a sum of squares of real bilinear forms on real^m x real^n vanishes at a point (x0, y0)
   with x0 non-zero, then the sum of squares equals a sum of m-1 squares of bilinear forms plus
   a sum of squares of bilinear forms that vanish identically on the slice y = y0.
*)

section \<open>Sums of squares of bilinear forms that vanish at a point\<close>

theory Bilinear_Zero_Point
  imports Bilinear_Basics
begin

paragraph \<open>Idea.\<close>

text \<open>Collect the forms in one vector \<open>w x y\<close>. The linear map \<open>x \<mapsto> w x y0\<close> sends \<open>x0\<close> to zero, so its image has dimension at most \<open>m - 1\<close>. The component of \<open>w\<close> in that image gives \<open>m - 1\<close> squares, and the orthogonal component vanishes for \<open>y = y0\<close>.\<close>

paragraph \<open>Scope.\<close>

text \<open>The number of squares in the second sum is not bounded here, and nothing is said about sums of squares without such a zero.\<close>

paragraph \<open>Open.\<close>

text \<open>Which bound replaces \<open>m - 1\<close> when the sum of squares has several zeros in general position?\<close>

subsection \<open>Reducing to forms indexed by the coordinate pairs\<close>

text \<open>A product of two coordinates is bilinear. Reason: this is the definition.\<close>

lemma bilinear_coordinate_product: "bilinear (\<lambda>(x :: real^'m::finite) (y :: real^'n::finite). x $ a * y $ b)"
  by (auto simp: bilinear_def intro!: linearI simp: algebra_simps)

text \<open>Any number of squares can be replaced by one square for each pair of coordinates. Reason: the sum of squares is a semidefinite quadratic form in the products \<open>x $ a * y $ b\<close>, and such a form is a sum of as many squares as it has variables.\<close>

theorem bilinear_gram_reduce:
  fixes l :: "nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes l: "\<And>k. k < s \<Longrightarrow> bilinear (l k)"
  shows "\<exists>F :: ('m \<times> 'n) \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>q. bilinear (F q)) \<and>
    (\<forall>x y. (\<Sum>q\<in>UNIV. (F q x y)\<^sup>2) = (\<Sum>k<s. (l k x y)\<^sup>2))"
proof -
  define L where "L k q = l k (axis (fst q) 1) (axis (snd q) 1)" for k and q :: "'m \<times> 'n"
  define G where "G q q' = (\<Sum>k<s. L k q * L k q')" for q q' :: "'m \<times> 'n"
  define z where "z x y q = x $ fst q * y $ snd q"
    for x :: "real^'m" and y :: "real^'n" and q :: "'m \<times> 'n"
  have sym: "G q q' = G q' q" for q q'
    unfolding G_def by (simp add: mult.commute)
  have lk: "l k x y = (\<Sum>q\<in>UNIV. L k q * z x y q)" if "k < s" for k x y
    unfolding L_def z_def by (rule bilinear_expand_pairs[OF l[OF that]])
  have quad: "(\<Sum>q\<in>UNIV. \<Sum>q'\<in>UNIV. G q q' * v q * v q') = (\<Sum>k<s. (\<Sum>q\<in>UNIV. L k q * v q)\<^sup>2)"
    for v :: "('m \<times> 'n) \<Rightarrow> real"
  proof -
    have "(\<Sum>q\<in>UNIV. \<Sum>q'\<in>UNIV. G q q' * v q * v q')
        = (\<Sum>q\<in>UNIV. \<Sum>q'\<in>UNIV. \<Sum>k<s. L k q * v q * (L k q' * v q'))"
      by (intro sum.cong refl) (simp add: G_def sum_distrib_right sum_distrib_left mult_ac)
    also have "\<dots> = (\<Sum>q\<in>UNIV. \<Sum>k<s. \<Sum>q'\<in>UNIV. L k q * v q * (L k q' * v q'))"
      by (intro sum.cong refl) (rule sum.swap)
    also have "\<dots> = (\<Sum>k<s. \<Sum>q\<in>UNIV. \<Sum>q'\<in>UNIV. L k q * v q * (L k q' * v q'))"
      by (rule sum.swap)
    also have "\<dots> = (\<Sum>k<s. (\<Sum>q\<in>UNIV. L k q * v q)\<^sup>2)"
      by (simp add: power2_eq_square sum_product)
    finally show ?thesis .
  qed
  have psd: "0 \<le> (\<Sum>q\<in>UNIV. \<Sum>q'\<in>UNIV. G q q' * v q * v q')" for v
    unfolding quad by (intro sum_nonneg) simp
  have finU: "finite (UNIV :: ('m \<times> 'n) set)"
    by simp
  obtain c where c: "\<And>v. (\<Sum>q\<in>UNIV. \<Sum>q'\<in>UNIV. G q q' * v q * v q') =
      (\<Sum>t<CARD('m \<times> 'n). (\<Sum>q\<in>UNIV. c t q * v q)\<^sup>2)"
    using semidefinite_form_sum_squares[where B = G and J = "UNIV :: ('m \<times> 'n) set",
        OF finU sym psd]
    by auto
  obtain idx :: "'m \<times> 'n \<Rightarrow> nat" where idx: "bij_betw idx UNIV {0..<CARD('m \<times> 'n)}"
    using ex_bij_betw_finite_nat[OF finU] by blast
  define F where "F q = (\<lambda>x y. \<Sum>p\<in>UNIV. c (idx q) p * (x $ fst p * y $ snd p))" for q :: "'m \<times> 'n"
  have "bilinear (F q)" for q
    unfolding F_def
    by (rule bilinear_sum_combination) (auto intro: bilinear_coordinate_product)
  moreover have "(\<Sum>q\<in>UNIV. (F q x y)\<^sup>2) = (\<Sum>k<s. (l k x y)\<^sup>2)" for x y
  proof -
    have "(\<Sum>q\<in>UNIV. (F q x y)\<^sup>2) = (\<Sum>t\<in>{0..<CARD('m \<times> 'n)}. (\<Sum>p\<in>UNIV. c t p * z x y p)\<^sup>2)"
      unfolding F_def z_def
      using sum.reindex_bij_betw[OF idx, of "\<lambda>t. (\<Sum>p\<in>UNIV. c t p * (x $ fst p * y $ snd p))\<^sup>2"]
      by simp
    also have "\<dots> = (\<Sum>t<CARD('m \<times> 'n). (\<Sum>p\<in>UNIV. c t p * z x y p)\<^sup>2)"
      by (simp add: atLeast0LessThan)
    also have "\<dots> = (\<Sum>q\<in>UNIV. \<Sum>q'\<in>UNIV. G q q' * z x y q * z x y q')"
      by (rule c[symmetric])
    also have "\<dots> = (\<Sum>k<s. (\<Sum>q\<in>UNIV. L k q * z x y q)\<^sup>2)"
      by (rule quad)
    also have "\<dots> = (\<Sum>k<s. (l k x y)\<^sup>2)"
    proof (rule sum.cong[OF refl])
      fix k assume "k \<in> {..<s}"
      then have "k < s"
        by simp
      then show "(\<Sum>q\<in>UNIV. L k q * z x y q)\<^sup>2 = (l k x y)\<^sup>2"
        using lk by simp
    qed
    finally show ?thesis .
  qed
  ultimately show ?thesis
    by blast
qed

subsection \<open>Splitting off the part that lives on a subspace\<close>

text \<open>For a subspace \<open>U\<close> of a finite-dimensional Euclidean space, the squared norm is the sum of
  \<open>dim U\<close> squares of linear functionals plus the squares of further functionals that vanish on
  \<open>U\<close>. Reason: take an orthonormal basis of \<open>U\<close>; the second family is the coordinates of the part of a
  vector orthogonal to \<open>U\<close>.\<close>

lemma orthogonal_projection_squares:
  fixes U :: "(real^'k::finite) set"
  assumes U: "subspace U"
  shows "\<exists>(e1 :: nat \<Rightarrow> real^'k) (e2 :: 'k \<Rightarrow> real^'k).
    (\<forall>v. v \<bullet> v = (\<Sum>t<dim U. (e1 t \<bullet> v)\<^sup>2) + (\<Sum>j\<in>UNIV. (e2 j \<bullet> v)\<^sup>2)) \<and>
    (\<forall>j. \<forall>u\<in>U. e2 j \<bullet> u = 0)"
proof -
  obtain S where S1: "S \<subseteq> U" and S2: "pairwise orthogonal S" and S3: "\<And>x. x \<in> S \<Longrightarrow> norm x = 1"
    and S4: "independent S" and S5: "card S = dim U" and S6: "span S = U"
    using orthonormal_basis_subspace[OF U] by blast
  have finS: "finite S"
    using S4 by (rule independent_imp_finite)
  have orth: "b \<bullet> c = (if b = c then 1 else 0)" if "b \<in> S" "c \<in> S" for b c
  proof (cases "b = c")
    case True
    then show ?thesis
      using S3[OF that(1)] by (simp add: dot_square_norm)
  next
    case False
    then show ?thesis
      using S2 that by (auto simp: pairwise_def orthogonal_def)
  qed
  define p where "p v = (\<Sum>b\<in>S. (v \<bullet> b) *\<^sub>R b)" for v :: "real^'k"
  have pU: "p u = u" if "u \<in> U" for u
  proof -
    have uS: "u \<in> span S"
      using that S6 by simp
    show ?thesis
      unfolding p_def by (rule orthonormal_basis_expand[OF S2 S3 uS finS])
  qed
  have pL: "p v \<bullet> w = (\<Sum>b\<in>S. (v \<bullet> b) * (b \<bullet> w))" for v w
    by (simp add: p_def inner_sum_left)
  have pR: "w \<bullet> p v = (\<Sum>b\<in>S. (v \<bullet> b) * (w \<bullet> b))" for v w
    by (simp add: p_def inner_sum_right)
  have cp: "c \<bullet> p v = v \<bullet> c" if "c \<in> S" for c v
  proof -
    have "c \<bullet> p v = (\<Sum>b\<in>S. if b = c then v \<bullet> c else 0)"
      unfolding pR
    proof (rule sum.cong[OF refl])
      fix b assume bS: "b \<in> S"
      show "(v \<bullet> b) * (c \<bullet> b) = (if b = c then v \<bullet> c else 0)"
        using orth[OF that bS] by (cases "b = c") auto
    qed
    also have "\<dots> = v \<bullet> c"
      by (simp add: sum.delta[OF finS] that)
    finally show ?thesis .
  qed
  have pp: "p v \<bullet> p v = (\<Sum>b\<in>S. (v \<bullet> b)\<^sup>2)" for v
  proof -
    have "p v \<bullet> p v = (\<Sum>b\<in>S. (v \<bullet> b) * (b \<bullet> p v))"
      by (rule pL)
    also have "\<dots> = (\<Sum>b\<in>S. (v \<bullet> b)\<^sup>2)"
      by (rule sum.cong[OF refl]) (simp add: cp power2_eq_square)
    finally show ?thesis .
  qed
  have vp: "v \<bullet> p v = p v \<bullet> p v" for v
  proof -
    have "v \<bullet> p v = (\<Sum>b\<in>S. (v \<bullet> b) * (v \<bullet> b))"
      by (rule pR)
    then show ?thesis
      unfolding pp by (simp add: power2_eq_square)
  qed
  have split: "v \<bullet> v = (\<Sum>b\<in>S. (v \<bullet> b)\<^sup>2) + (v - p v) \<bullet> (v - p v)" for v
  proof -
    have E1: "(v - p v) \<bullet> (v - p v) = v \<bullet> v - v \<bullet> p v - p v \<bullet> v + p v \<bullet> p v"
      by (simp add: inner_diff_left inner_diff_right)
    have E2: "p v \<bullet> v = v \<bullet> p v"
      by (rule inner_commute)
    show ?thesis
      using E1 E2 vp[of v] pp[of v] by linarith
  qed
  have selfadj: "p v \<bullet> w = v \<bullet> p w" for v w
    unfolding pL pR by (rule sum.cong[OF refl]) (simp add: inner_commute mult.commute)
  have coord: "(z :: real^'k) \<bullet> z = (\<Sum>j\<in>UNIV. (z \<bullet> axis j 1)\<^sup>2)" for z
  proof -
    have ax: "z \<bullet> axis j 1 = z $ j" for j
      by (simp add: cart_eq_inner_axis)
    show ?thesis
      by (simp only: ax) (simp add: inner_vec_def power2_eq_square)
  qed
  define e2 where "e2 j = axis j 1 - p (axis j 1)" for j :: 'k
  have e2v: "e2 j \<bullet> v = (v - p v) \<bullet> axis j 1" for j v
  proof -
    have h1: "axis j (1::real) \<bullet> v = v \<bullet> axis j 1"
      by (rule inner_commute)
    have h2: "p (axis j (1::real)) \<bullet> v = p v \<bullet> axis j 1"
      using selfadj[of "axis j 1" v] inner_commute[of "axis j (1::real)" "p v"] by simp
    show ?thesis
      by (simp add: e2_def inner_diff_left inner_diff_right h1 h2)
  qed
  obtain h where h: "bij_betw h {0..<card S} S"
    using ex_bij_betw_nat_finite[OF finS] by blast
  define e1 where "e1 = h"
  have "(\<Sum>t<dim U. (e1 t \<bullet> v)\<^sup>2) = (\<Sum>b\<in>S. (v \<bullet> b)\<^sup>2)" for v
  proof -
    have "(\<Sum>t<dim U. (e1 t \<bullet> v)\<^sup>2) = (\<Sum>t\<in>{0..<card S}. (h t \<bullet> v)\<^sup>2)"
      unfolding e1_def S5[symmetric] by (simp add: atLeast0LessThan)
    also have "\<dots> = (\<Sum>b\<in>S. (b \<bullet> v)\<^sup>2)"
      using sum.reindex_bij_betw[OF h, of "\<lambda>b. (b \<bullet> v)\<^sup>2"] by simp
    finally show ?thesis
      by (simp add: inner_commute)
  qed
  then have A1: "\<And>v. (\<Sum>t<dim U. (e1 t \<bullet> v)\<^sup>2) = (\<Sum>b\<in>S. (v \<bullet> b)\<^sup>2)"
    by blast
  have A2: "(\<Sum>j\<in>UNIV. (e2 j \<bullet> v)\<^sup>2) = (v - p v) \<bullet> (v - p v)" for v
    unfolding e2v by (rule coord[symmetric])
  have A3: "v \<bullet> v = (\<Sum>t<dim U. (e1 t \<bullet> v)\<^sup>2) + (\<Sum>j\<in>UNIV. (e2 j \<bullet> v)\<^sup>2)" for v
    using A1[of v] A2[of v] split[of v] by linarith
  have A4: "e2 j \<bullet> u = 0" if "u \<in> U" for j u
    unfolding e2v using pU[OF that] by simp
  show ?thesis
    using A3 A4 by blast
qed

text \<open>A linear map that sends a non-zero vector to zero has an image of dimension at most \<open>m - 1\<close>. Reason: the hyperplane orthogonal to that vector has the same image.\<close>

lemma dim_range_vanishing:
  fixes f :: "real^'m::finite \<Rightarrow> real^'k::finite"
  assumes lin: "linear f" and x0: "x0 \<noteq> 0" and z: "f x0 = 0"
  shows "dim (range f) \<le> CARD('m) - 1"
proof -
  define H where "H = {x :: real^'m. x0 \<bullet> x = 0}"
  have "range f = f ` H"
  proof
    show "f ` H \<subseteq> range f"
      by auto
  next
    show "range f \<subseteq> f ` H"
    proof
      fix y assume "y \<in> range f"
      then obtain x where y: "y = f x"
        by auto
      define c where "c = (x0 \<bullet> x) / (x0 \<bullet> x0)"
      define x' where "x' = x - c *\<^sub>R x0"
      have "x0 \<bullet> x0 \<noteq> 0"
        using x0 by simp
      then have "x' \<in> H"
        unfolding H_def x'_def c_def by (simp add: inner_diff_right)
      moreover have "f x' = y"
        unfolding x'_def y using linear_diff[OF lin] linear_cmul[OF lin] z by simp
      ultimately show "y \<in> f ` H"
        by force
    qed
  qed
  then have "dim (range f) \<le> dim H"
    using dim_image_le[OF lin, of H] by simp
  moreover have "dim H = CARD('m) - 1"
    unfolding H_def using dim_hyperplane[OF x0] by simp
  ultimately show ?thesis
    by simp
qed

subsection \<open>The theorem\<close>

text \<open>If the sum of squares vanishes at \<open>(x0, y0)\<close>, then \<open>m - 1\<close> squares can be split off so that the remaining ones vanish on the whole slice \<open>y = y0\<close>. Reason: collect the forms in one vector. For \<open>y = y0\<close> it runs through a subspace \<open>U\<close> of dimension at most \<open>m - 1\<close>. The components in \<open>U\<close> give the first squares, and the components orthogonal to \<open>U\<close> vanish on the slice.\<close>

theorem sum_squares_vanishing_at_point:
  fixes l :: "nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes l: "\<And>k. k < s \<Longrightarrow> bilinear (l k)" and x0: "x0 \<noteq> 0"
    and zero: "(\<Sum>k<s. (l k x0 y0)\<^sup>2) = 0"
  shows "\<exists>(g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real) (h :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real) (r :: nat).
    (\<forall>t. bilinear (g t)) \<and> (\<forall>t. bilinear (h t)) \<and> (\<forall>t x. h t x y0 = 0) \<and>
    (\<forall>x y. (\<Sum>k<s. (l k x y)\<^sup>2) = (\<Sum>t<CARD('m) - 1. (g t x y)\<^sup>2) + (\<Sum>t<r. (h t x y)\<^sup>2))"
proof -
  obtain F :: "('m \<times> 'n) \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real"
    where Fb: "\<And>q. bilinear (F q)"
      and FE: "\<And>x y. (\<Sum>q\<in>UNIV. (F q x y)\<^sup>2) = (\<Sum>k<s. (l k x y)\<^sup>2)"
    using bilinear_gram_reduce[where l = l and s = s, OF l] by blast
  define w where "w x y = ((\<chi> q. F q x y) :: real^('m \<times> 'n))" for x y
  have ww: "w x y \<bullet> w x y = (\<Sum>q\<in>UNIV. (F q x y)\<^sup>2)" for x y
    by (simp add: w_def inner_vec_def power2_eq_square)
  have comb: "e \<bullet> w x y = (\<Sum>q\<in>UNIV. e $ q * F q x y)" for e x y
    by (simp add: w_def inner_vec_def mult.commute)
  have bil: "bilinear (\<lambda>x y. e \<bullet> w x y)" for e :: "real^('m \<times> 'n)"
    unfolding comb by (rule bilinear_sum_combination) (use Fb in simp)
  define phi where "phi x = w x y0" for x
  have lin: "linear phi"
  proof (rule linearI)
    have fx: "linear (\<lambda>x. F q x y)" for q y
      using Fb[of q] by (simp add: bilinear_def)
    show "phi (x + x') = phi x + phi x'" for x x'
      unfolding phi_def w_def by (simp add: vec_eq_iff linear_add[OF fx])
    show "phi (c *\<^sub>R x) = c *\<^sub>R phi x" for c x
      unfolding phi_def w_def by (simp add: vec_eq_iff linear_cmul[OF fx])
  qed
  have phi0: "phi x0 = 0"
  proof -
    have "(\<Sum>q\<in>UNIV. (F q x0 y0)\<^sup>2) = 0"
      using FE zero by simp
    then have "F q x0 y0 = 0" for q
      by (cases q) (auto simp: sum_nonneg_eq_0_iff)
    then show ?thesis
      by (simp add: phi_def w_def vec_eq_iff)
  qed
  define U where "U = range phi"
  have Usub: "subspace U"
    unfolding U_def using linear_subspace_image[OF lin subspace_UNIV] by simp
  have dimU: "dim U \<le> CARD('m) - 1"
    unfolding U_def by (rule dim_range_vanishing[OF lin x0 phi0])
  obtain e1 :: "nat \<Rightarrow> real^('m \<times> 'n)" and e2 :: "('m \<times> 'n) \<Rightarrow> real^('m \<times> 'n)"
    where par: "\<And>v. v \<bullet> v = (\<Sum>t<dim U. (e1 t \<bullet> v)\<^sup>2) + (\<Sum>j\<in>UNIV. (e2 j \<bullet> v)\<^sup>2)"
      and ann: "\<And>j u. u \<in> U \<Longrightarrow> e2 j \<bullet> u = 0"
    using orthogonal_projection_squares[OF Usub] by blast
  have finK: "finite (UNIV :: ('m \<times> 'n) set)"
    by simp
  obtain eK :: "nat \<Rightarrow> 'm \<times> 'n" where eK: "bij_betw eK {0..<CARD('m \<times> 'n)} UNIV"
    using ex_bij_betw_nat_finite[OF finK] by blast
  define g where "g t = (\<lambda>x y. if t < dim U then e1 t \<bullet> w x y else 0)" for t
  define hh where "hh t = (\<lambda>x y. if t < CARD('m \<times> 'n) then e2 (eK t) \<bullet> w x y else 0)" for t
  have gb: "bilinear (g t)" for t
  proof (cases "t < dim U")
    case True
    then show ?thesis
      unfolding g_def using bil[of "e1 t"] by simp
  next
    case False
    then show ?thesis
      unfolding g_def using bilinear_zero_form by simp
  qed
  have hb: "bilinear (hh t)" for t
  proof (cases "t < CARD('m \<times> 'n)")
    case True
    then show ?thesis
      unfolding hh_def using bil[of "e2 (eK t)"] by simp
  next
    case False
    then show ?thesis
      unfolding hh_def using bilinear_zero_form by simp
  qed
  have h0: "hh t x y0 = 0" for t x
  proof (cases "t < CARD('m \<times> 'n)")
    case True
    have "phi x \<in> U"
      unfolding U_def by simp
    then have "e2 (eK t) \<bullet> phi x = 0"
      by (rule ann)
    then show ?thesis
      unfolding hh_def phi_def using True by simp
  next
    case False
    then show ?thesis
      unfolding hh_def by simp
  qed
  have eq: "(\<Sum>k<s. (l k x y)\<^sup>2) = (\<Sum>t<CARD('m) - 1. (g t x y)\<^sup>2) + (\<Sum>t<CARD('m \<times> 'n). (hh t x y)\<^sup>2)"
    for x y
  proof -
    have "(\<Sum>t<CARD('m) - 1. (g t x y)\<^sup>2) = (\<Sum>t<dim U. (e1 t \<bullet> w x y)\<^sup>2)"
    proof -
      have "(\<Sum>t<dim U. (g t x y)\<^sup>2) = (\<Sum>t<CARD('m) - 1. (g t x y)\<^sup>2)"
        by (rule sum.mono_neutral_left) (use dimU in \<open>auto simp: g_def\<close>)
      moreover have "(\<Sum>t<dim U. (g t x y)\<^sup>2) = (\<Sum>t<dim U. (e1 t \<bullet> w x y)\<^sup>2)"
        by (rule sum.cong) (simp_all add: g_def)
      ultimately show ?thesis
        by simp
    qed
    moreover have "(\<Sum>t<CARD('m \<times> 'n). (hh t x y)\<^sup>2) = (\<Sum>j\<in>UNIV. (e2 j \<bullet> w x y)\<^sup>2)"
    proof -
      have "(\<Sum>t<CARD('m \<times> 'n). (hh t x y)\<^sup>2) = (\<Sum>t\<in>{0..<CARD('m \<times> 'n)}. (e2 (eK t) \<bullet> w x y)\<^sup>2)"
        by (rule sum.cong) (simp_all add: atLeast0LessThan hh_def)
      also have "\<dots> = (\<Sum>j\<in>UNIV. (e2 j \<bullet> w x y)\<^sup>2)"
        using sum.reindex_bij_betw[OF eK, of "\<lambda>j. (e2 j \<bullet> w x y)\<^sup>2"] by simp
      finally show ?thesis .
    qed
    ultimately show ?thesis
      using par[of "w x y"] ww[of x y] FE[of x y] by linarith
  qed
  show ?thesis
    using gb hb h0 eq by (intro exI[of _ g] exI[of _ hh] exI[of _ "CARD('m \<times> 'n)"]) blast
qed

end
