(*  Title:      Bilinear_Squares_Cap.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A uniform cap on the number of squares needed for a sum of squares of real bilinear forms on
   real^m x real^n with m >= n >= 8: (m-1)(n-1)+1 squares always suffice. The proof counts
   dimensions to find a quadratic relation among the products of the forms as soon as there are
   more than (m-1)(n-1)+1 forms, and then removes one square at a time.
*)

section \<open>A cap on the number of squares of bilinear forms\<close>

theory Bilinear_Squares_Cap
  imports Bilinear_Basics "HOL-Types_To_Sets.Types_To_Sets"
begin

paragraph \<open>Idea.\<close>

text \<open>The products of more than \<open>(m - 1) * (n - 1) + 1\<close> bilinear forms satisfy a non-trivial quadratic relation. Adding a multiple of that relation to the identity Gram matrix keeps the sum of squares, and at the first multiple where the matrix becomes singular one square disappears. Repeating this reaches the cap.\<close>

paragraph \<open>Scope.\<close>

text \<open>The bound is an upper bound for \<open>m \<ge> n \<ge> 8\<close>. It does not say that some form needs that many squares. It is a consequence of known results on quadratic persistence and is not claimed here as new.\<close>

paragraph \<open>Open.\<close>

text \<open>For which \<open>m \<ge> n \<ge> 8\<close>, if any, is the cap attained?\<close>

subsection \<open>The relation theorem for forms indexed by an initial segment of the naturals\<close>

text \<open>The theorem \<open>sum_squares_one_quadratic_relation\<close> is stated for a finite index type. We
  transfer it to the index set \<open>{..<s}\<close> by introducing a local type isomorphic to it.\<close>

lemmas relation_internalized = sum_squares_one_quadratic_relation[internalize_sort "'k::finite"]

text \<open>Vectors that satisfy one non-trivial quadratic relation lose one square, for families indexed below \<open>s\<close>. Reason: this is the theorem for finite types, read through a type with \<open>s\<close> elements.\<close>

lemma sum_squares_one_relation_nat:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes sym: "\<And>i j. A i j = A j i" and i0: "i0 < s" and j0: "j0 < s" and nz: "A i0 j0 \<noteq> 0"
  shows "\<exists>T :: nat \<Rightarrow> nat \<Rightarrow> real. \<forall>v. (\<Sum>i<s. \<Sum>j<s. A i j * v i * v j) = 0 \<longrightarrow>
    (\<Sum>i<s. (v i)\<^sup>2) = (\<Sum>t<s - 1. (\<Sum>i<s. T t i * v i)\<^sup>2)"
proof -
  have ne: "{..<s} \<noteq> {}"
    using i0 by auto
  {
    assume ex: "\<exists>(Rep :: 'b \<Rightarrow> nat) Abs. type_definition Rep Abs {..<s}"
    then obtain rep :: "'b \<Rightarrow> nat" and ab :: "nat \<Rightarrow> 'b"
      where tdef: "type_definition rep ab {..<s}"
      by blast
    interpret td: type_definition rep ab "{..<s}"
      by (rule tdef)
    have bij: "bij_betw rep (UNIV :: 'b set) {..<s}"
      unfolding bij_betw_def by (auto simp: inj_on_def td.Rep_inject td.Rep_range)
    have fin: "class.finite TYPE('b)"
      unfolding class.finite_def using bij_betw_finite[OF bij] by simp
    have card: "CARD('b) = s"
      using bij_betw_same_card[OF bij] by simp
    have R: "(\<Sum>a\<in>(UNIV :: 'b set). g (rep a)) = (\<Sum>i<s. g i)" for g :: "nat \<Rightarrow> real"
      using sum.reindex_bij_betw[OF bij, of g] by simp
    define A' where "A' a b = A (rep a) (rep b)" for a b
    have sym': "A' a b = A' b a" for a b
      unfolding A'_def by (rule sym)
    have nz': "A' (ab i0) (ab j0) \<noteq> 0"
      unfolding A'_def using nz i0 j0 by (simp add: td.Abs_inverse)
    obtain T' where T': "\<forall>v. (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. A' a b * v a * v b) = 0 \<longrightarrow>
        (\<Sum>a\<in>UNIV. (v a)\<^sup>2) = (\<Sum>t<CARD('b) - 1. (\<Sum>a\<in>UNIV. T' t a * v a)\<^sup>2)"
      using relation_internalized[where A = A', OF fin sym' nz']
      by blast
    define T where "T t i = (if i < s then T' t (ab i) else 0)" for t i
    have main: "(\<Sum>i<s. \<Sum>j<s. A i j * v i * v j) = 0 \<longrightarrow>
        (\<Sum>i<s. (v i)\<^sup>2) = (\<Sum>t<s - 1. (\<Sum>i<s. T t i * v i)\<^sup>2)" for v :: "nat \<Rightarrow> real"
    proof -
      define v' where "v' a = v (rep a)" for a
      have quad: "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. A' a b * v' a * v' b) = (\<Sum>i<s. \<Sum>j<s. A i j * v i * v j)"
      proof -
        have inner: "(\<Sum>b\<in>UNIV. A' a b * v' a * v' b) = (\<Sum>j<s. A (rep a) j * v (rep a) * v j)" for a
          unfolding A'_def v'_def using R[of "\<lambda>j. A (rep a) j * v (rep a) * v j"] by simp
        have "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. A' a b * v' a * v' b)
            = (\<Sum>a\<in>UNIV. \<Sum>j<s. A (rep a) j * v (rep a) * v j)"
          by (simp add: inner)
        also have "\<dots> = (\<Sum>i<s. \<Sum>j<s. A i j * v i * v j)"
          using R[of "\<lambda>i. \<Sum>j<s. A i j * v i * v j"] by simp
        finally show ?thesis .
      qed
      have norm: "(\<Sum>a\<in>UNIV. (v' a)\<^sup>2) = (\<Sum>i<s. (v i)\<^sup>2)"
        unfolding v'_def using R[of "\<lambda>i. (v i)\<^sup>2"] by simp
      have lin: "(\<Sum>a\<in>UNIV. T' t a * v' a) = (\<Sum>i<s. T t i * v i)" for t
      proof -
        have "T' t a = T t (rep a)" for a
          unfolding T_def using td.Rep[of a] by (simp add: td.Rep_inverse)
        then have "(\<Sum>a\<in>UNIV. T' t a * v' a) = (\<Sum>a\<in>UNIV. T t (rep a) * v (rep a))"
          unfolding v'_def by simp
        also have "\<dots> = (\<Sum>i<s. T t i * v i)"
          using R[of "\<lambda>i. T t i * v i"] by simp
        finally show ?thesis .
      qed
      show ?thesis
        using T'[rule_format, of v'] quad norm lin card by simp
    qed
    have ?thesis
      by (rule exI[of _ T]) (use main in blast)
  } note * = this[cancel_type_definition, OF ne]
  show ?thesis
    by (rule *)
qed

subsection \<open>Removing one square from a relation\<close>

text \<open>A non-trivial symmetric relation among the products of \<open>s\<close> forms saves one square. Reason: apply the previous lemma to the values of the forms at each point. The coefficients \<open>T\<close> do not depend on the point, so the new functions are again bilinear.\<close>

theorem bilinear_squares_drop_one:
  fixes l :: "nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'c::real_vector \<Rightarrow> real"
  assumes l: "\<And>i. i < s \<Longrightarrow> bilinear (l i)"
    and sym: "\<And>i j. A i j = A j i" and i0: "i0 < s" and j0: "j0 < s" and nz: "A i0 j0 \<noteq> 0"
    and rel: "\<And>x y. (\<Sum>i<s. \<Sum>j<s. A i j * (l i x y * l j x y)) = 0"
  shows "\<exists>g :: nat \<Rightarrow> 'a \<Rightarrow> 'c \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<s - 1. (g t x y)\<^sup>2) = (\<Sum>i<s. (l i x y)\<^sup>2))"
proof -
  obtain T where T: "\<forall>v. (\<Sum>i<s. \<Sum>j<s. A i j * v i * v j) = 0 \<longrightarrow>
      (\<Sum>i<s. (v i)\<^sup>2) = (\<Sum>t<s - 1. (\<Sum>i<s. T t i * v i)\<^sup>2)"
    using sum_squares_one_relation_nat[OF sym i0 j0 nz] by blast
  define g where "g = (\<lambda>t x y. \<Sum>i<s. T t i * l i x y)"
  have "bilinear (g t)" for t
    unfolding g_def by (rule bilinear_sum_combination) (use l in simp)
  moreover have "(\<Sum>t<s - 1. (g t x y)\<^sup>2) = (\<Sum>i<s. (l i x y)\<^sup>2)" for x y
  proof -
    have "(\<Sum>i<s. \<Sum>j<s. A i j * l i x y * l j x y) = 0"
      using rel[of x y] by (simp add: mult.assoc)
    then show ?thesis
      unfolding g_def using T[rule_format, of "\<lambda>i. l i x y"] by simp
  qed
  ultimately show ?thesis
    by blast
qed

subsection \<open>Linear dependence by counting dimensions\<close>

definition fscale :: "real \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> real) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real"
  where "fscale c f = (\<lambda>x y. c * f x y)"

text \<open>The functions of two arguments form a vector space. Reason: the operations are pointwise.\<close>

lemma fscale_vector_space: "vector_space (fscale :: real \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> real) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real)"
  by unfold_locales (simp_all add: fscale_def fun_eq_iff plus_fun_def algebra_simps)

context vector_space
begin

text \<open>A family with more members than the size of a spanning set satisfies a non-trivial linear relation. Reason: otherwise its members would be distinct and independent, hence no more than the spanning vectors.\<close>

lemma dependent_family:
  fixes f :: "'p \<Rightarrow> 'b"
  assumes P: "finite P" and W: "finite W" and in_span: "\<And>p. p \<in> P \<Longrightarrow> f p \<in> span W"
    and card: "card W < card P"
  shows "\<exists>c. (\<Sum>p\<in>P. c p *s f p) = 0 \<and> (\<exists>p\<in>P. c p \<noteq> 0)"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have triv: "\<And>c. (\<Sum>p\<in>P. c p *s f p) = 0 \<Longrightarrow> \<forall>p\<in>P. c p = 0"
    by blast
  have inj: "inj_on f P"
  proof (rule inj_onI)
    fix p q assume pq: "p \<in> P" "q \<in> P" "f p = f q"
    show "p = q"
    proof (rule ccontr)
      assume ne: "p \<noteq> q"
      define c where "c r = (if r = p then (1::'a) else if r = q then - 1 else 0)" for r
      have "(\<Sum>r\<in>P. c r *s f r) = (\<Sum>r\<in>{p, q}. c r *s f r)"
        by (rule sum.mono_neutral_right) (use P pq in \<open>auto simp: c_def\<close>)
      also have "\<dots> = 0"
        using ne pq(3) by (simp add: c_def scale_left_diff_distrib)
      finally have "\<forall>r\<in>P. c r = 0"
        by (rule triv)
      then have "c p = 0"
        using pq(1) by blast
      then show False
        by (simp add: c_def)
    qed
  qed
  have ind: "independent (f ` P)"
  proof (rule independent_if_scalars_zero)
    show "finite (f ` P)"
      using P by simp
  next
    fix c v assume sum: "(\<Sum>x\<in>f ` P. c x *s x) = 0" and v: "v \<in> f ` P"
    have "(\<Sum>p\<in>P. c (f p) *s f p) = 0"
      using sum sum.reindex[OF inj, of "\<lambda>x. c x *s x"] by simp
    then have "\<forall>p\<in>P. c (f p) = 0"
      by (rule triv[of "\<lambda>p. c (f p)"])
    then show "c v = 0"
      using v by auto
  qed
  have sub: "f ` P \<subseteq> span W"
    using in_span by auto
  have "card (f ` P) \<le> card W"
    using independent_span_bound[OF W ind sub] by simp
  then show False
    using card card_image[OF inj] by simp
qed

end

definition mon :: "'m \<Rightarrow> 'm \<Rightarrow> 'n \<Rightarrow> 'n \<Rightarrow> (real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real)"
  where "mon a c b d = (\<lambda>x y. x $ a * x $ c * (y $ b * y $ d))"

text \<open>The two factors in \<open>x\<close> can be exchanged. Reason: multiplication is commutative.\<close>

lemma mon_swap_left: "mon a c b d = mon c a b d"
  unfolding mon_def by (simp add: fun_eq_iff mult_ac)

text \<open>The two factors in \<open>y\<close> can be exchanged. Reason: multiplication is commutative.\<close>

lemma mon_swap_right: "mon a c b d = mon a c d b"
  unfolding mon_def by (simp add: fun_eq_iff mult_ac)

text \<open>The monomials with ordered indices span all of them. Reason: the two exchanges put any pair of indices in order.\<close>

lemma mon_in_span:
  fixes hm :: "'m::finite \<Rightarrow> nat" and hn :: "'n::finite \<Rightarrow> nat"
  shows "mon a c b d \<in> module.span (fscale :: real \<Rightarrow> (real^'m \<Rightarrow> real^'n \<Rightarrow> real) \<Rightarrow> _)
    ((\<lambda>((a, c), (b, d)). mon a c b d) ` ({(a, c). hm a \<le> hm c} \<times> {(b, d). hn b \<le> hn d}))"
proof -
  interpret fs: vector_space "fscale :: real \<Rightarrow> (real^'m \<Rightarrow> real^'n \<Rightarrow> real) \<Rightarrow> _"
    by (rule fscale_vector_space)
  define M where "M = (\<lambda>((a, c), (b, d)). mon a c b d) `
    ({(a, c). hm a \<le> hm c} \<times> {(b, d). hn b \<le> hn d})"
  have base: "mon a' c' b' d' \<in> fs.span M" if "hm a' \<le> hm c'" "hn b' \<le> hn d'" for a' c' b' d'
  proof -
    have "mon a' c' b' d' \<in> M"
      unfolding M_def using that by (auto intro: image_eqI[where x = "((a', c'), (b', d'))"])
    then show ?thesis
      by (rule fs.span_base)
  qed
  consider "hm a \<le> hm c" "hn b \<le> hn d" | "hm c \<le> hm a" "hn b \<le> hn d"
    | "hm a \<le> hm c" "hn d \<le> hn b" | "hm c \<le> hm a" "hn d \<le> hn b"
    by (meson linorder_le_cases)
  then have "mon a c b d \<in> fs.span M"
  proof cases
    case 1
    then show ?thesis
      by (rule base)
  next
    case 2
    then show ?thesis
      using base[of c a b d] mon_swap_left[of a c b d] by simp
  next
    case 3
    then show ?thesis
      using base[of a c d b] mon_swap_right[of a c b d] by simp
  next
    case 4
    then show ?thesis
      using base[of c a d b] mon_swap_left[of a c b d] mon_swap_right[of c a b d] by simp
  qed
  then show ?thesis
    unfolding M_def .
qed

text \<open>The product of two bilinear forms is a combination of the ordered monomials. Reason: expand both forms in coordinates and multiply out.\<close>

lemma bilinear_product_in_span:
  fixes l1 l2 :: "real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
    and hm :: "'m \<Rightarrow> nat" and hn :: "'n \<Rightarrow> nat"
  assumes l1: "bilinear l1" and l2: "bilinear l2"
  shows "(\<lambda>x y. l1 x y * l2 x y) \<in> module.span
    (fscale :: real \<Rightarrow> (real^'m \<Rightarrow> real^'n \<Rightarrow> real) \<Rightarrow> _)
    ((\<lambda>((a, c), (b, d)). mon a c b d) ` ({(a, c). hm a \<le> hm c} \<times> {(b, d). hn b \<le> hn d}))"
proof -
  interpret fs: vector_space "fscale :: real \<Rightarrow> (real^'m \<Rightarrow> real^'n \<Rightarrow> real) \<Rightarrow> _"
    by (rule fscale_vector_space)
  define M where "M = (\<lambda>((a, c), (b, d)). mon a c b d) `
    ({(a, c). hm a \<le> hm c} \<times> {(b, d). hn b \<le> hn d})"
  define L1 where "L1 a b = l1 (axis a 1) (axis b 1)" for a b
  define L2 where "L2 c d = l2 (axis c 1) (axis d 1)" for c d
  have e1: "l1 x y = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. L1 a b * (x $ a * y $ b))" for x y
    unfolding L1_def by (rule bilinear_expand[OF l1])
  have e2: "l2 x y = (\<Sum>c\<in>UNIV. \<Sum>d\<in>UNIV. L2 c d * (x $ c * y $ d))" for x y
    unfolding L2_def by (rule bilinear_expand[OF l2])
  define S where "S = (\<Sum>a\<in>UNIV. \<Sum>c\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>d\<in>UNIV.
    fscale (L1 a b * L2 c d) (mon a c b d))"
  have "(\<lambda>x y. l1 x y * l2 x y) = S"
  proof (intro ext)
    fix x y
    have "S x y = (\<Sum>a\<in>UNIV. \<Sum>c\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>d\<in>UNIV.
        (L1 a b * L2 c d) * (x $ a * x $ c * (y $ b * y $ d)))"
      unfolding S_def by (simp add: sum_of_functions_apply fscale_def mon_def)
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. L1 a b * (x $ a * y $ b)) *
        (\<Sum>c\<in>UNIV. \<Sum>d\<in>UNIV. L2 c d * (x $ c * y $ d))"
      by (simp add: sum_product mult_ac)
    also have "\<dots> = l1 x y * l2 x y"
      using e1[of x y] e2[of x y] by simp
    finally show "l1 x y * l2 x y = S x y"
      by simp
  qed
  moreover have "S \<in> fs.span M"
    unfolding S_def M_def by (intro fs.span_sum fs.span_scale mon_in_span)
  ultimately show ?thesis
    unfolding M_def by simp
qed

subsection \<open>Products of bilinear forms are dependent\<close>

text \<open>If there are more pairs of forms than ordered monomials, the products of the forms satisfy a non-trivial symmetric relation. Reason: all the products lie in the span of the monomials. A relation on the pairs \<open>i \<le> j\<close> becomes symmetric by dividing each coefficient between \<open>(i, j)\<close> and \<open>(j, i)\<close>, and it stays non-trivial.\<close>

theorem bilinear_products_dependent:
  fixes l :: "nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes l: "\<And>i. i < s \<Longrightarrow> bilinear (l i)"
    and big: "CARD('m) * (CARD('m) + 1) * (CARD('n) * (CARD('n) + 1)) < 2 * s * (s + 1)"
  shows "\<exists>A :: nat \<Rightarrow> nat \<Rightarrow> real. (\<forall>i j. A i j = A j i) \<and> (\<exists>i0<s. \<exists>j0<s. A i0 j0 \<noteq> 0) \<and>
    (\<forall>x y. (\<Sum>i<s. \<Sum>j<s. A i j * (l i x y * l j x y)) = 0)"
proof -
  have fm: "finite (UNIV :: 'm set)" and fn: "finite (UNIV :: 'n set)"
    by simp_all
  obtain hm :: "'m \<Rightarrow> nat" where hm: "bij_betw hm UNIV {0..<CARD('m)}"
    using ex_bij_betw_finite_nat[OF fm] by blast
  obtain hn :: "'n \<Rightarrow> nat" where hn: "bij_betw hn UNIV {0..<CARD('n)}"
    using ex_bij_betw_finite_nat[OF fn] by blast
  define Pm where "Pm = {(a, c). hm a \<le> hm c}"
  define Pn where "Pn = {(b, d). hn b \<le> hn d}"
  define M where "M = (\<lambda>((a, c), (b, d)). mon a c b d) ` (Pm \<times> Pn)"
  define P where "P = {(i, j). i \<le> j \<and> j < s}"
  have finPm: "finite Pm"
    unfolding Pm_def by (rule finite_subset[where B = UNIV]) simp_all
  have finPn: "finite Pn"
    unfolding Pn_def by (rule finite_subset[where B = UNIV]) simp_all
  have finM: "finite M"
    unfolding M_def by (intro finite_imageI finite_cartesian_product finPm finPn)
  have finP: "finite P"
    unfolding P_def by (rule finite_subset[of _ "{..<s} \<times> {..<s}"]) auto
  have cardM: "card M \<le> card Pm * card Pn"
    unfolding M_def
    using card_image_le[OF finite_cartesian_product[OF finPm finPn]]
    by (simp add: card_cartesian_product)
  have cm: "card Pm * 2 \<le> CARD('m) * (CARD('m) + 1)"
    unfolding Pm_def by (rule card_ordered_pairs_le[OF hm])
  have cn: "card Pn * 2 \<le> CARD('n) * (CARD('n) + 1)"
    unfolding Pn_def by (rule card_ordered_pairs_le[OF hn])
  have cP: "card P * 2 = s * (s + 1)"
    unfolding P_def by (rule card_ordered_pairs)
  have prod: "(card Pm * 2) * (card Pn * 2) \<le> (CARD('m) * (CARD('m) + 1)) * (CARD('n) * (CARD('n) + 1))"
    by (rule mult_le_mono[OF cm cn])
  have cardMP: "card M < card P"
  proof -
    have e: "(card Pm * 2) * (card Pn * 2) = 4 * (card Pm * card Pn)"
      by simp
    have e2: "4 * card M \<le> 4 * (card Pm * card Pn)"
      using cardM by simp
    have "2 * s * (s + 1) = 4 * card P"
      using cP by simp
    then show ?thesis
      using prod e e2 big by linarith
  qed
  define f where "f = (\<lambda>p :: nat \<times> nat. (\<lambda>x y. l (fst p) x y * l (snd p) x y)
      :: real^'m \<Rightarrow> real^'n \<Rightarrow> real)"
  have inspan: "f p \<in> module.span
      (fscale :: real \<Rightarrow> (real^'m \<Rightarrow> real^'n \<Rightarrow> real) \<Rightarrow> _) M" if "p \<in> P" for p
  proof -
    obtain i j where pe: "p = (i, j)"
      by (cases p)
    then have ij: "i < s" "j < s"
      using that unfolding P_def by auto
    have b1: "bilinear (l i)" and b2: "bilinear (l j)"
      by (rule l[OF ij(1)], rule l[OF ij(2)])
    show ?thesis
      unfolding f_def M_def Pm_def Pn_def pe
      using bilinear_product_in_span[OF b1 b2, of hm hn] by simp
  qed
  interpret fs: vector_space "fscale :: real \<Rightarrow> (real^'m \<Rightarrow> real^'n \<Rightarrow> real) \<Rightarrow> _"
    by (rule fscale_vector_space)
  from fs.dependent_family[where f = f and P = P and W = M, OF finP finM inspan cardMP]
  obtain c where c: "(\<Sum>p\<in>P. fscale (c p) (f p)) = 0" and cex: "\<exists>p\<in>P. c p \<noteq> 0"
    by blast
  obtain p0 where p0: "p0 \<in> P" "c p0 \<noteq> 0"
    using cex by blast
  define C where "C i j = (if i \<le> j \<and> j < s then c (i, j) else 0)" for i j
  define A where "A i j = (C i j + C j i) / 2" for i j
  have sym: "A i j = A j i" for i j
    by (simp add: A_def add.commute)
  obtain i0 j0 where p0e: "p0 = (i0, j0)"
    by (cases p0)
  have ij: "i0 \<le> j0" "j0 < s"
    using p0(1) unfolding P_def p0e by simp_all
  have cz: "c (i0, j0) \<noteq> 0"
    using p0(2) unfolding p0e .
  have nz: "A i0 j0 \<noteq> 0"
  proof (cases "i0 = j0")
    case True
    then show ?thesis
      using ij cz by (simp add: A_def C_def)
  next
    case False
    then have ge: "\<not> j0 \<le> i0"
      using ij by simp
    show ?thesis
      using ij cz ge by (simp add: A_def C_def)
  qed
  have rel: "(\<Sum>i<s. \<Sum>j<s. A i j * (l i x y * l j x y)) = 0" for x y
  proof -
    let ?u = "\<lambda>i j. l i x y * l j x y"
    have swap: "(\<Sum>i<s. \<Sum>j<s. C j i * ?u i j) = (\<Sum>i<s. \<Sum>j<s. C i j * ?u i j)"
      by (subst sum.swap) (simp add: mult.commute)
    have "(\<Sum>i<s. \<Sum>j<s. A i j * ?u i j)
        = (\<Sum>i<s. \<Sum>j<s. (C i j * ?u i j + C j i * ?u i j) / 2)"
      by (intro sum.cong refl) (simp add: A_def field_simps)
    also have "\<dots> = ((\<Sum>i<s. \<Sum>j<s. C i j * ?u i j) + (\<Sum>i<s. \<Sum>j<s. C j i * ?u i j)) / 2"
      by (simp only: sum_divide_distrib[symmetric] sum.distrib)
    also have "\<dots> = (\<Sum>i<s. \<Sum>j<s. C i j * ?u i j)"
      unfolding swap by simp
    also have "\<dots> = (\<Sum>z \<in> {..<s} \<times> {..<s}. C (fst z) (snd z) * ?u (fst z) (snd z))"
      by (simp add: sum.cartesian_product case_prod_unfold)
    also have "\<dots> = (\<Sum>z \<in> P. c z * ?u (fst z) (snd z))"
      by (rule sum.mono_neutral_cong_right)
         (auto simp: P_def C_def split: prod.splits)
    also have "\<dots> = (\<Sum>p\<in>P. fscale (c p) (f p)) x y"
      by (simp add: sum_of_functions_apply fscale_def f_def)
    also have "\<dots> = 0"
      using c by simp
    finally show ?thesis .
  qed
  show ?thesis
  proof (intro exI[where x = A] conjI allI)
    fix i j
    show "A i j = A j i"
      by (rule sym)
  next
    show "\<exists>i0<s. \<exists>j0<s. A i0 j0 \<noteq> 0"
      using nz ij(2) le_less_trans[OF ij(1) ij(2)] by blast
  next
    fix x y
    show "(\<Sum>i<s. \<Sum>j<s. A i j * (l i x y * l j x y)) = 0"
      by (rule rel)
  qed
qed

subsection \<open>The inequality\<close>

text \<open>From \<open>(m - 1) * (n - 1) + 2\<close> forms on there are more pairs of forms than ordered monomials. Reason: write \<open>n = 8 + a\<close> and \<open>m = 8 + a + b\<close>. The difference of the two sides is 120 plus a polynomial in \<open>a\<close> and \<open>b\<close> without negative coefficients.\<close>

lemma cap_inequality:
  fixes m n :: nat
  assumes n8: "8 \<le> n" and nm: "n \<le> m"
  shows "m * (m + 1) * (n * (n + 1)) < 2 * ((m - 1) * (n - 1) + 2) * ((m - 1) * (n - 1) + 2 + 1)"
proof -
  obtain a where a: "n = 8 + a"
    using le_Suc_ex[OF n8] by auto
  obtain b where b: "m = 8 + a + b"
    using le_Suc_ex[OF nm[unfolded a]] by auto
  have m1: "m - 1 = 7 + a + b"
    unfolding a b by arith
  have n1: "n - 1 = 7 + a"
    unfolding a by arith
  define Q where "Q = a * a * a * a + 2 * a * a * a * b + 22 * a * a * a + a * a * b * b
      + 33 * a * a * b + 165 * a * a + 11 * a * b * b + 165 * a * b + 436 * a
      + 26 * b * b + 218 * b"
  have key: "2 * ((7 + a + b) * (7 + a) + 2) * ((7 + a + b) * (7 + a) + 2 + 1)
      = (8 + a + b) * (8 + a + b + 1) * ((8 + a) * (8 + a + 1)) + (Q + 120)"
    unfolding Q_def by (simp add: algebra_simps)
  have "0 \<le> Q"
    by simp
  have lhs: "m * (m + 1) * (n * (n + 1)) = (8 + a + b) * (8 + a + b + 1) * ((8 + a) * (8 + a + 1))"
    by (simp only: a b)
  have rhs: "2 * ((m - 1) * (n - 1) + 2) * ((m - 1) * (n - 1) + 2 + 1) =
      2 * ((7 + a + b) * (7 + a) + 2) * ((7 + a + b) * (7 + a) + 2 + 1)"
    by (simp only: m1 n1)
  show ?thesis
    unfolding lhs rhs using key \<open>0 \<le> Q\<close> by linarith
qed

subsection \<open>The cap\<close>

text \<open>Every sum of squares of bilinear forms can be written with \<open>(m - 1) * (n - 1) + 1\<close> squares, for \<open>m \<ge> n \<ge> 8\<close>. Reason: as long as there are more squares, the inequality gives a relation, and the relation saves one square. The proof is by induction on the number of squares.\<close>

theorem bilinear_squares_cap:
  fixes l :: "nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes mn: "CARD('n) \<le> CARD('m)" and n8: "8 \<le> CARD('n)"
    and l: "\<And>i. i < s \<Longrightarrow> bilinear (l i)"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<(CARD('m) - 1) * (CARD('n) - 1) + 1. (g t x y)\<^sup>2) = (\<Sum>i<s. (l i x y)\<^sup>2))"
proof -
  define N where "N = (CARD('m) - 1) * (CARD('n) - 1) + 1"
  have claim: "\<forall>f :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>i<s'. bilinear (f i)) \<longrightarrow>
      (\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
        (\<forall>x y. (\<Sum>t<N. (g t x y)\<^sup>2) = (\<Sum>i<s'. (f i x y)\<^sup>2)))" for s' :: nat
  proof (induction s')
    case 0
    show ?case
      by (intro allI impI exI[of _ "\<lambda>t. (\<lambda>x y. 0)"]) (simp add: bilinear_zero_form)
  next
    case (Suc s')
    show ?case
    proof (intro allI impI)
      fix f :: "nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real"
      assume fl: "\<forall>i<Suc s'. bilinear (f i)"
      then have f: "\<And>i. i < Suc s' \<Longrightarrow> bilinear (f i)"
        by blast
      show "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
          (\<forall>x y. (\<Sum>t<N. (g t x y)\<^sup>2) = (\<Sum>i<Suc s'. (f i x y)\<^sup>2))"
      proof (cases "Suc s' \<le> N")
        case True
        define g where "g t = (if t < Suc s' then f t else (\<lambda>x y. 0))" for t
        have gb: "bilinear (g t)" for t
          unfolding g_def using f bilinear_zero_form by auto
        have "(\<Sum>t<N. (g t x y)\<^sup>2) = (\<Sum>i<Suc s'. (f i x y)\<^sup>2)" for x y
        proof -
          have "(\<Sum>t<Suc s'. (g t x y)\<^sup>2) = (\<Sum>t<Suc s'. (f t x y)\<^sup>2)"
            by (rule sum.cong) (simp_all add: g_def)
          moreover have "(\<Sum>t<Suc s'. (g t x y)\<^sup>2) = (\<Sum>t<N. (g t x y)\<^sup>2)"
            by (rule sum.mono_neutral_left) (use True in \<open>auto simp: g_def\<close>)
          ultimately show ?thesis
            by simp
        qed
        with gb show ?thesis
          by blast
      next
        case False
        then have s0: "(CARD('m) - 1) * (CARD('n) - 1) + 2 \<le> Suc s'"
          unfolding N_def by simp
        have big: "CARD('m) * (CARD('m) + 1) * (CARD('n) * (CARD('n) + 1))
            < 2 * Suc s' * (Suc s' + 1)"
        proof -
          have "2 * ((CARD('m) - 1) * (CARD('n) - 1) + 2) * ((CARD('m) - 1) * (CARD('n) - 1) + 2 + 1)
              \<le> 2 * Suc s' * (Suc s' + 1)"
            by (intro mult_le_mono) (use s0 in simp_all)
          then show ?thesis
            using cap_inequality[OF n8 mn] by linarith
        qed
        obtain A i0 j0 where A: "\<And>i j. A i j = A j i" and i0: "i0 < Suc s'" and j0: "j0 < Suc s'"
          and nz: "A i0 j0 \<noteq> 0"
          and rel: "\<And>x y. (\<Sum>i<Suc s'. \<Sum>j<Suc s'. A i j * (f i x y * f j x y)) = 0"
          using bilinear_products_dependent[where l = f and s = "Suc s'", OF f big] by blast
        obtain g where g: "\<And>t. bilinear (g t)"
          and eq: "\<And>x y. (\<Sum>t<Suc s' - 1. (g t x y)\<^sup>2) = (\<Sum>i<Suc s'. (f i x y)\<^sup>2)"
          using bilinear_squares_drop_one[where l = f and s = "Suc s'", OF f A i0 j0 nz rel] by blast
        obtain g' where g': "\<And>t. bilinear (g' t)"
          and eq': "\<And>x y. (\<Sum>t<N. (g' t x y)\<^sup>2) = (\<Sum>i<s'. (g i x y)\<^sup>2)"
          using Suc.IH[rule_format, of g] g by blast
        show ?thesis
          using g' eq' eq by (intro exI[of _ g']) simp
      qed
    qed
  qed
  have lall: "\<forall>i<s. bilinear (l i)"
    using l by blast
  from claim[of s] lall show ?thesis
    unfolding N_def by blast
qed

end
