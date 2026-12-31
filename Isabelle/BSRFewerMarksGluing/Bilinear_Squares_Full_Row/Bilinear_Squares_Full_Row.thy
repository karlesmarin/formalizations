(*  Title:      Bilinear_Squares_Full_Row.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Two blocks of forms that both contain a large space of forms alpha(x) (p . b) cannot have
   linearly independent products, whatever linear change is made to the variables b of one.
*)

section \<open>An obstruction to independent products\<close>

theory Bilinear_Squares_Full_Row
  imports "Bilinear_Squares_Gluing.Bilinear_Squares_Glue"
begin

paragraph \<open>Idea.\<close>

text \<open>Two subspaces whose dimensions add up to at least \<open>DIM('b) + 2\<close> share two independent vectors \<open>p\<close> and \<open>q\<close>. The products \<open>(\<alpha> x * (p \<bullet> b)) * (\<beta> z * (q \<bullet> b))\<close> and \<open>(\<alpha> x * (q \<bullet> b)) * (\<beta> z * (p \<bullet> b))\<close> are then equal, which is a linear relation among the products of the two blocks. An invertible change of the variables \<open>b\<close> does not alter the dimensions, and any other linear change makes the products dependent by itself.\<close>

paragraph \<open>Scope.\<close>

text \<open>This is an obstruction only. When the dimensions are smaller, the theorem does not say that the products can be made independent.\<close>

paragraph \<open>Open.\<close>

text \<open>Which condition on the two blocks guarantees that some change of variables makes the products independent?\<close>

text \<open>
  A block \<open>f\<close> contains the direction \<open>\<alpha>\<close> with the space \<open>L\<close> if every product
  \<open>\<alpha> x * (p \<bullet> b)\<close> with \<open>p \<in> L\<close> is a linear combination of the forms of the block.
\<close>

definition contains_direction ::
  "nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'b::real_inner \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> real) \<Rightarrow> 'b set \<Rightarrow> bool" where
  "contains_direction s f \<alpha> L \<longleftrightarrow>
     (\<forall>p\<in>L. \<exists>a. \<forall>x b. \<alpha> x * (p \<bullet> b) = (\<Sum>i<s. a i * f i x b))"

text \<open>If both blocks contain a direction and the two spaces are too large to be in general
  position, then the products of the blocks are dependent. Reason: the spaces share orthonormal
  vectors \<open>p\<close> and \<open>q\<close>, and exchanging them between the blocks gives the same product. The
  coefficients \<open>C\<close> below write this exchange. They are not all zero, because the same
  combination evaluated at two different points, \<open>p\<close> and \<open>q\<close>, gives \<open>\<alpha> x0 * \<beta> z0\<close>. This is the only
  use of the hypotheses on \<open>x0\<close> and \<open>z0\<close>.\<close>

theorem full_row_obstruction:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b::euclidean_space \<Rightarrow> real"
    and g :: "nat \<Rightarrow> 'c \<Rightarrow> 'b \<Rightarrow> real"
  assumes \<alpha>: "\<alpha> x0 \<noteq> 0" and \<beta>: "\<beta> z0 \<noteq> 0"
    and L1: "subspace L1" and L2: "subspace L2"
    and f: "contains_direction s f \<alpha> L1" and g: "contains_direction t g \<beta> L2"
    and dims: "DIM('b) + 2 \<le> dim L1 + dim L2"
  shows "\<not> cross_independent s f t g"
proof
  assume cross: "cross_independent s f t g"
  have "dim {x + y |x y. x \<in> L1 \<and> y \<in> L2} \<le> DIM('b)"
    by (rule dim_subset_UNIV)
  then have two: "2 \<le> dim (L1 \<inter> L2)"
    using dim_sums_Int[OF L1 L2] dims by linarith
  obtain B where B: "B \<subseteq> L1 \<inter> L2" "pairwise orthogonal B" "\<And>x. x \<in> B \<Longrightarrow> norm x = 1"
      "independent B" "card B = dim (L1 \<inter> L2)" "span B = L1 \<inter> L2"
    using orthonormal_basis_subspace[OF subspace_inter[OF L1 L2]] by blast
  have "\<not> card B \<le> Suc 0"
    using two B(5) by simp
  moreover have "finite B"
    using B(4) by (rule independent_imp_finite)
  ultimately obtain p q where pq: "p \<in> B" "q \<in> B" "p \<noteq> q"
    using card_le_Suc0_iff_eq by blast
  have unit: "p \<bullet> p = 1" "q \<bullet> q = 1" and orth: "p \<bullet> q = 0" "q \<bullet> p = 0"
    using B(2,3) pq by (auto simp: dot_square_norm pairwise_def orthogonal_def)
  have p: "p \<in> L1" "p \<in> L2" and q: "q \<in> L1" "q \<in> L2"
    using B(1) pq by auto
  obtain a where a: "\<And>x b. \<alpha> x * (p \<bullet> b) = (\<Sum>i<s. a i * f i x b)"
    using f p(1) unfolding contains_direction_def by metis
  obtain a' where a': "\<And>x b. \<alpha> x * (q \<bullet> b) = (\<Sum>i<s. a' i * f i x b)"
    using f q(1) unfolding contains_direction_def by metis
  obtain c where c: "\<And>z b. \<beta> z * (p \<bullet> b) = (\<Sum>j<t. c j * g j z b)"
    using g p(2) unfolding contains_direction_def by metis
  obtain c' where c': "\<And>z b. \<beta> z * (q \<bullet> b) = (\<Sum>j<t. c' j * g j z b)"
    using g q(2) unfolding contains_direction_def by metis
  define C where "C i j = a i * c' j - a' i * c j" for i j
  have key: "(\<Sum>i<s. \<Sum>j<t. C i j * (f i x b * g j z b'))
      = \<alpha> x * \<beta> z * ((p \<bullet> b) * (q \<bullet> b') - (q \<bullet> b) * (p \<bullet> b'))" for x z b b'
  proof -
    have "(\<Sum>i<s. \<Sum>j<t. C i j * (f i x b * g j z b'))
        = (\<Sum>i<s. a i * f i x b) * (\<Sum>j<t. c' j * g j z b')
          - (\<Sum>i<s. a' i * f i x b) * (\<Sum>j<t. c j * g j z b')"
      by (simp add: C_def sum_product sum_subtractf left_diff_distrib right_diff_distrib mult_ac)
    then show ?thesis
      unfolding a[symmetric] a'[symmetric] c[symmetric] c'[symmetric]
      by (simp add: algebra_simps)
  qed
  have "(\<Sum>i<s. \<Sum>j<t. C i j * (f i x b * g j z b)) = 0" for x z b
    unfolding key by (simp add: mult.commute)
  then have "\<forall>i<s. \<forall>j<t. C i j = 0"
    using cross unfolding cross_independent_def by blast
  then have "(\<Sum>i<s. \<Sum>j<t. C i j * (f i x0 p * g j z0 q)) = 0"
    by simp
  then show False
    unfolding key using \<alpha> \<beta> by (simp add: unit orth)
qed

text \<open>Replacing \<open>b\<close> by \<open>T b\<close> replaces the space \<open>L\<close> of a direction by its image under the adjoint
  map. Reason: \<open>q \<bullet> T b = adjoint T q \<bullet> b\<close>, so the same coefficients work.\<close>

lemma contains_direction_change:
  fixes T :: "'b::euclidean_space \<Rightarrow> 'b"
  assumes T: "linear T" and g: "contains_direction t g \<beta> L"
  shows "contains_direction t (\<lambda>j z b. g j z (T b)) \<beta> (adjoint T ` L)"
  unfolding contains_direction_def
proof
  fix q' assume "q' \<in> adjoint T ` L"
  then obtain q where q: "q \<in> L" "q' = adjoint T q"
    by blast
  obtain c where c: "\<And>z b. \<beta> z * (q \<bullet> b) = (\<Sum>j<t. c j * g j z b)"
    using g q(1) unfolding contains_direction_def by metis
  have "q' \<bullet> b = q \<bullet> T b" for b
    unfolding q(2) by (rule adjoint_clauses(2)[OF T])
  then show "\<exists>c. \<forall>z b. \<beta> z * (q' \<bullet> b) = (\<Sum>j<t. c j * g j z (T b))"
    using c by auto
qed

text \<open>No linear change of the variables \<open>b\<close> removes the obstruction, whether or not it is invertible.
  Reason: if the adjoint of \<open>T\<close> is injective on \<open>L2\<close>, the image of \<open>L2\<close> has the same dimension
  and the previous theorem applies. Otherwise some non-zero \<open>p\<close> in \<open>L2\<close> satisfies \<open>p \<bullet> T b = 0\<close>
  for all \<open>b\<close>. Then a non-trivial combination of the changed forms of the second block vanishes,
  and multiplying it by one form of the first block gives a relation among the products.\<close>

theorem full_row_obstruction_change:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b::euclidean_space \<Rightarrow> real"
    and g :: "nat \<Rightarrow> 'c \<Rightarrow> 'b \<Rightarrow> real"
  assumes \<alpha>: "\<alpha> x0 \<noteq> 0" and \<beta>: "\<beta> z0 \<noteq> 0"
    and L1: "subspace L1" and L2: "subspace L2"
    and f: "contains_direction s f \<alpha> L1" and g: "contains_direction t g \<beta> L2"
    and dims: "DIM('b) + 2 \<le> dim L1 + dim L2"
    and T: "linear T"
  shows "\<not> cross_independent s f t (\<lambda>j z b. g j z (T b))"
proof (cases "inj_on (adjoint T) L2")
  case True
  have span: "span L2 = L2"
    using L2 by (simp add: span_eq_iff)
  have "inj_on (adjoint T) (span L2)"
    unfolding span by (rule True)
  then have dim: "dim (adjoint T ` L2) = dim L2"
    by (rule dim_image_eq[OF adjoint_linear[OF T]])
  show ?thesis
  proof (rule full_row_obstruction[where ?\<alpha> = \<alpha> and ?\<beta> = \<beta> and ?L1.0 = L1
        and ?L2.0 = "adjoint T ` L2"])
    show "subspace (adjoint T ` L2)"
      by (rule linear_subspace_image[OF adjoint_linear[OF T] L2])
    show "contains_direction t (\<lambda>j z b. g j z (T b)) \<beta> (adjoint T ` L2)"
      by (rule contains_direction_change[OF T g])
    show "DIM('b) + 2 \<le> dim L1 + dim (adjoint T ` L2)"
      unfolding dim by (rule dims)
  qed (use \<alpha> \<beta> L1 f in auto)
next
  case False
  then obtain u v where uv: "u \<in> L2" "v \<in> L2" "u \<noteq> v" "adjoint T u = adjoint T v"
    unfolding inj_on_def by blast
  define p where "p = u - v"
  have p: "p \<in> L2" "p \<noteq> 0"
    using uv L2 by (simp_all add: p_def subspace_diff)
  have "adjoint T p = 0"
    using uv(4) by (simp add: p_def linear_diff[OF adjoint_linear[OF T]])
  then have pT: "p \<bullet> T b = 0" for b
    using adjoint_clauses(2)[OF T, of p b] by simp
  obtain c where c: "\<And>z b. \<beta> z * (p \<bullet> b) = (\<Sum>j<t. c j * g j z b)"
    using g p(1) unfolding contains_direction_def by blast
  have zero: "(\<Sum>j<t. c j * g j z (T b)) = 0" for z b
    unfolding c[symmetric] by (simp add: pT)
  have "(\<Sum>j<t. c j * g j z0 p) \<noteq> 0"
    unfolding c[symmetric] using \<beta> p(2) by simp
  then obtain j where j: "j < t" "c j \<noteq> 0"
    by (metis (no_types, lifting) lessThan_iff mult_zero_left sum.neutral)
  have "0 < s"
  proof (rule ccontr)
    assume "\<not> 0 < s"
    then have none: "\<alpha> x0 * (q \<bullet> q) = 0" if "q \<in> L1" for q
      using f that unfolding contains_direction_def by auto
    have "dim L2 \<le> DIM('b)"
      by (rule dim_subset_UNIV)
    then have "dim L1 \<noteq> 0"
      using dims by linarith
    then have "\<not> L1 \<subseteq> {0}"
      unfolding dim_eq_0 .
    then obtain q where q: "q \<in> L1" "q \<noteq> 0"
      by auto
    show False
      using none[OF q(1)] q(2) \<alpha> by simp
  qed
  show ?thesis
  proof
    assume cross: "cross_independent s f t (\<lambda>j z b. g j z (T b))"
    define C where "C i k = (if i = 0 then c k else 0)" for i k :: nat
    have "(\<Sum>k<t. C i k * (f i x b * g k z (T b)))
        = (if i = 0 then f i x b else 0) * (\<Sum>k<t. c k * g k z (T b))" for i x z b
      by (simp add: C_def sum_distrib_left mult_ac)
    then have "(\<Sum>i<s. \<Sum>k<t. C i k * (f i x b * g k z (T b))) = 0" for x z b
      by (simp add: zero)
    then have "\<forall>i<s. \<forall>k<t. C i k = 0"
      using cross[unfolded cross_independent_def, THEN spec, of C] by simp
    then have "C 0 j = 0"
      using \<open>0 < s\<close> j(1) by simp
    then show False
      using j(2) by (simp add: C_def)
  qed
qed

text \<open>A block that contains a direction with a space of dimension larger than half of
  \<open>DIM('b) + 1\<close> cannot be glued with a copy of itself. Reason: it is the previous result with
  both spaces equal. For \<open>DIM('b) = 4\<close> a space of dimension 3 is already too large, and for
  \<open>DIM('b) = 5\<close> it is not.\<close>

corollary full_row_no_self_gluing:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b::euclidean_space \<Rightarrow> real"
  assumes \<alpha>: "\<alpha> x0 \<noteq> 0" and L: "subspace L" and f: "contains_direction s f \<alpha> L"
    and dims: "DIM('b) + 1 < 2 * dim L"
    and T: "linear T"
  shows "\<not> cross_independent s f s (\<lambda>j x b. f j x (T b))"
  by (rule full_row_obstruction_change[OF \<alpha> \<alpha> L L f f _ T]) (use dims in simp)

end
