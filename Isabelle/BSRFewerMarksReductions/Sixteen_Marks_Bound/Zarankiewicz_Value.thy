(*  Title:      Zarankiewicz_Value.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   The second-order extended Zarankiewicz number of the 6 by 6 grid is 25.
*)

section \<open>The value is twenty-five\<close>

theory Zarankiewicz_Value
  imports Sixteen_Marks_Bound Table_25 Display_Reductions.Grid_Rectangles
begin

paragraph \<open>Idea.\<close>

text \<open>The upper bound is \<open>sixteen_marks_at_most_25\<close>. For the lower bound, the table of \<open>Table_25\<close> has sixteen marks and
  nine unions in stars, and no sum of fewer than 25 squares gives its form. That theorem is about forms with
  coefficients, so the bilinear forms are first written with their coefficients.\<close>

paragraph \<open>Scope.\<close>

text \<open>The number is the maximum of \<open>|S| + |E|\<close> over the irreducible displays whose marks \<open>S\<close> are a rectangle-free set of
  the largest possible size and whose unions \<open>E\<close> are disjoint stars outside \<open>S\<close>. Only the 6 by 6 grid is treated.\<close>

paragraph \<open>Open.\<close>

text \<open>Which is the first grid on which this number is not the largest length of a sum of squares?\<close>

subsection \<open>Coefficients of a bilinear form\<close>

text \<open>A bilinear form is determined by its values at the pairs of basis vectors. Reason: expand both vectors in the
  basis, whose members are numbered by \<open>r\<close> and \<open>c\<close>.\<close>

lemma bilinear_coefficients:
  fixes h :: "real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes h: "bilinear h" and r: "bij_betw r {..<m} UNIV" and c: "bij_betw c {..<n} UNIV"
  shows "h X Y = (\<Sum>i<m. \<Sum>j<n. h (axis (r i) 1) (axis (c j) 1) * X $ r i * Y $ c j)"
proof -
  have X: "X = (\<Sum>a\<in>UNIV. X $ a *\<^sub>R axis a 1)" and Y: "Y = (\<Sum>b\<in>UNIV. Y $ b *\<^sub>R axis b 1)"
    using basis_expansion[of X] basis_expansion[of Y] by (simp_all add: scalar_mult_eq_scaleR)
  have "h X Y = h (\<Sum>a\<in>UNIV. X $ a *\<^sub>R axis a 1) (\<Sum>b\<in>UNIV. Y $ b *\<^sub>R axis b 1)"
    using X Y by simp
  also have "\<dots> = (\<Sum>(a, b)\<in>UNIV \<times> UNIV. h (X $ a *\<^sub>R axis a 1) (Y $ b *\<^sub>R axis b 1))"
    by (rule bilinear_sum[OF h])
  also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. h (axis a 1) (axis b 1) * X $ a * Y $ b)"
    unfolding sum.cartesian_product[symmetric]
    by (intro sum.cong refl) (simp add: bilinear_lmul[OF h] bilinear_rmul[OF h] mult_ac)
  also have "\<dots> = (\<Sum>i<m. \<Sum>b\<in>UNIV. h (axis (r i) 1) (axis b 1) * X $ r i * Y $ b)"
    by (rule sum.reindex_bij_betw[OF r, symmetric])
  also have "\<dots> = (\<Sum>i<m. \<Sum>j<n. h (axis (r i) 1) (axis (c j) 1) * X $ r i * Y $ c j)"
    by (intro sum.cong refl sum.reindex_bij_betw[OF c, symmetric])
  finally show ?thesis .
qed

subsection \<open>The table with nine unions\<close>

definition marks_25 :: "(nat \<times> nat) set" where
  "marks_25 = set [(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (1, 4), (2, 0), (2, 5), (3, 1), (3, 3), (3, 5), (4, 1), (4, 4),
    (5, 2), (5, 4), (5, 5)]"

definition unions_25 :: "(nat \<times> nat) set set" where
  "unions_25 = set [{(0, 3), (1, 5)}, {(1, 2), (4, 3)}, {(2, 1), (0, 4)}, {(2, 3), (5, 0)}, {(2, 4), (4, 3)},
    {(3, 2), (0, 4)}, {(4, 2), (5, 0)}, {(4, 5), (3, 0)}, {(5, 1), (1, 5)}]"

lemma marks_25_grid: "marks_25 \<subseteq> {0..<6} \<times> {0..<6}"
  unfolding marks_25_def by auto

lemma card_marks_25: "card marks_25 = 16"
  unfolding marks_25_def by (subst distinct_card) simp_all

lemma card_unions_25: "card unions_25 = 9"
  unfolding unions_25_def by (subst distinct_card) (simp_all add: doubleton_eq_iff)

text \<open>The marks have no rectangle. Reason: for any two marks in different rows and columns one of the other two corners
  is not a mark, and this is computed.\<close>

lemma c4_free_marks_25: "c4_free marks_25"
proof -
  have corners: "\<forall>p\<in>marks_25. \<forall>q\<in>marks_25. fst p \<noteq> fst q \<longrightarrow> snd p \<noteq> snd q \<longrightarrow>
      \<not> ((fst p, snd q) \<in> marks_25 \<and> (fst q, snd p) \<in> marks_25)"
    unfolding marks_25_def by code_simp
  show ?thesis
    unfolding c4_free_def
  proof (intro allI impI notI)
    fix i i' j j'
    assume "i \<noteq> i'" "j \<noteq> j'" "(i, j) \<in> marks_25 \<and> (i, j') \<in> marks_25 \<and> (i', j) \<in> marks_25 \<and> (i', j') \<in> marks_25"
    then show False
      using corners[rule_format, of "(i, j)" "(i', j')"] by simp
  qed
qed

text \<open>The unions are disjoint stars outside the marks. Reason: the first cell written in each union is in no other.\<close>

lemma stars_25: "stars_outside marks_25 unions_25"
  unfolding stars_outside_def
proof
  show "\<forall>e\<in>unions_25. \<exists>p q. e = {p, q} \<and> p \<noteq> q \<and> p \<in> {0..<6} \<times> {0..<6} - marks_25 \<and> q \<in> {0..<6} \<times> {0..<6} - marks_25"
    unfolding unions_25_def marks_25_def set_simps ball_simps
    by (intro conjI TrueI; rule exI, rule exI, rule conjI, rule refl, simp)
  show "\<forall>e\<in>unions_25. \<exists>p\<in>e. \<forall>e'\<in>unions_25. p \<in> e' \<longrightarrow> e' = e"
    unfolding unions_25_def by simp
qed

text \<open>The display of the table is the sum of 25 squares written in \<open>Table_25\<close>. Reason: both sums are written out.\<close>

lemma display_25:
  "display r c marks_25 unions_25 X Y =
    (\<Sum>p\<leftarrow>[(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (1, 4), (2, 0), (2, 5), (3, 1), (3, 3), (3, 5), (4, 1), (4, 4),
      (5, 2), (5, 4), (5, 5)]. (X $ r (fst p) * Y $ c (snd p))\<^sup>2) +
    (\<Sum>(p, q)\<leftarrow>[((0, 3), (1, 5)), ((1, 2), (4, 3)), ((2, 1), (0, 4)), ((2, 3), (5, 0)), ((2, 4), (4, 3)),
      ((3, 2), (0, 4)), ((4, 2), (5, 0)), ((4, 5), (3, 0)), ((5, 1), (1, 5))].
      (X $ r (fst p) * Y $ c (snd p) + X $ r (fst q) * Y $ c (snd q))\<^sup>2)"
proof -
  have marks: "(\<Sum>p\<in>marks_25. f p) = (\<Sum>p\<leftarrow>[(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (1, 4), (2, 0), (2, 5), (3, 1), (3, 3),
      (3, 5), (4, 1), (4, 4), (5, 2), (5, 4), (5, 5)]. f p)" for f :: "nat \<times> nat \<Rightarrow> real"
    unfolding marks_25_def by (rule sum.distinct_set_conv_list) simp
  have unions: "(\<Sum>e\<in>unions_25. f e) = (\<Sum>e\<leftarrow>[{(0, 3), (1, 5)}, {(1, 2), (4, 3)}, {(2, 1), (0, 4)}, {(2, 3), (5, 0)},
      {(2, 4), (4, 3)}, {(3, 2), (0, 4)}, {(4, 2), (5, 0)}, {(4, 5), (3, 0)}, {(5, 1), (1, 5)}]. f e)"
    for f :: "(nat \<times> nat) set \<Rightarrow> real"
    unfolding unions_25_def by (rule sum.distinct_set_conv_list) (simp add: doubleton_eq_iff)
  show ?thesis
    unfolding display_def marks unions by (simp add: cell_value_def)
qed

text \<open>The table is irreducible for any numbering of the variables. Reason: a sum of squares of bilinear forms for the
  display gives, through the coefficients, one for the form of \<open>table_25_needs_25_squares\<close>.\<close>

lemma irreducible_25:
  fixes r :: "nat \<Rightarrow> 'm::finite" and c :: "nat \<Rightarrow> 'n::finite"
  assumes r: "bij_betw r {..<6} UNIV" and c: "bij_betw c {..<6} UNIV"
  shows "irreducible_display r c marks_25 unions_25"
  unfolding irreducible_display_def
proof (intro allI impI)
  fix K and g :: "nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real"
  assume g: "\<forall>t<K. bilinear (g t)" and eq: "\<forall>x y. (\<Sum>t<K. (g t x y)\<^sup>2) = display r c marks_25 unions_25 x y"
  define b where "b t p = g t (axis (r (fst p)) 1) (axis (c (snd p)) 1)" for t and p :: "nat \<times> nat"
  define X :: "(nat \<Rightarrow> real) \<Rightarrow> real^'m" where "X x = (\<chi> a. x (the_inv_into {..<6} r a))" for x
  define Y :: "(nat \<Rightarrow> real) \<Rightarrow> real^'n" where "Y y = (\<chi> a. y (the_inv_into {..<6} c a))" for y
  have X: "X x $ r i = x i" if "i < 6" for x i
    unfolding X_def using the_inv_into_f_f[OF bij_betw_imp_inj_on[OF r]] that by simp
  have Y: "Y y $ c j = y j" if "j < 6" for y j
    unfolding Y_def using the_inv_into_f_f[OF bij_betw_imp_inj_on[OF c]] that by simp
  have "25 \<le> K"
  proof (rule table_25_needs_25_squares[of b K])
    fix x y :: "nat \<Rightarrow> real"
    have "(\<Sum>i<6. \<Sum>j<6. b t (i, j) * x i * y j) = g t (X x) (Y y)" if "t < K" for t
      using bilinear_coefficients[OF _ r c, of "g t" "X x" "Y y"] g that by (simp add: b_def X Y)
    then have "(\<Sum>t<K. (\<Sum>i<6. \<Sum>j<6. b t (i, j) * x i * y j)\<^sup>2) = display r c marks_25 unions_25 (X x) (Y y)"
      using eq by simp
    also have "\<dots> = (x 0 * y 0)\<^sup>2 + (x 0 * y 1)\<^sup>2 + (x 0 * y 2)\<^sup>2 +
      (x 0 * y 3 + x 1 * y 5)\<^sup>2 + (x 1 * y 0)\<^sup>2 + (x 1 * y 2 + x 4 * y 3)\<^sup>2 +
      (x 1 * y 3)\<^sup>2 + (x 1 * y 4)\<^sup>2 + (x 2 * y 0)\<^sup>2 +
      (x 2 * y 1 + x 0 * y 4)\<^sup>2 + (x 2 * y 3 + x 5 * y 0)\<^sup>2 + (x 2 * y 4 + x 4 * y 3)\<^sup>2 +
      (x 2 * y 5)\<^sup>2 + (x 3 * y 1)\<^sup>2 + (x 3 * y 2 + x 0 * y 4)\<^sup>2 +
      (x 3 * y 3)\<^sup>2 + (x 3 * y 5)\<^sup>2 + (x 4 * y 1)\<^sup>2 +
      (x 4 * y 2 + x 5 * y 0)\<^sup>2 + (x 4 * y 4)\<^sup>2 + (x 4 * y 5 + x 3 * y 0)\<^sup>2 +
      (x 5 * y 1 + x 1 * y 5)\<^sup>2 + (x 5 * y 2)\<^sup>2 + (x 5 * y 4)\<^sup>2 +
      (x 5 * y 5)\<^sup>2"
      unfolding display_25 by (simp add: X Y)
    finally show "(\<Sum>k<K. (\<Sum>i<6. \<Sum>j<6. b k (i, j) * x i * y j)\<^sup>2) = \<dots>" .
  qed
  then show "card marks_25 + card unions_25 \<le> K"
    unfolding card_marks_25 card_unions_25 by simp
qed

subsection \<open>The number\<close>

text \<open>The sizes of the irreducible displays with a maximum set of marks, for a numbering of the variables.\<close>

definition second_order_sizes :: "(nat \<Rightarrow> 6) \<Rightarrow> (nat \<Rightarrow> 6) \<Rightarrow> nat set" where
  "second_order_sizes r c = {card S + card E | S E.
     S \<subseteq> {0..<6} \<times> {0..<6} \<and> c4_free S \<and> (\<forall>S' :: (nat \<times> nat) set. S' \<subseteq> {0..<6} \<times> {0..<6} \<longrightarrow> c4_free S' \<longrightarrow> card S' \<le> card S) \<and>
     stars_outside S E \<and> irreducible_display r c S E}"

text \<open>The largest of these sizes is 25, so \<open>z\<^sub>2M(6,6) = 25\<close>. Reason: a maximum set of marks has sixteen cells, the upper
  bound is \<open>sixteen_marks_at_most_25\<close>, and the table above reaches it.\<close>

theorem second_order_zarankiewicz_6_6:
  assumes r: "bij_betw r {..<6} UNIV" and c: "bij_betw c {..<6} UNIV"
  shows "finite (second_order_sizes r c)" and "25 \<in> second_order_sizes r c" and "Max (second_order_sizes r c) = 25"
proof -
  have le: "k \<le> 25" if "k \<in> second_order_sizes r c" for k
  proof -
    obtain S E where S: "S \<subseteq> {0..<6} \<times> {0..<6}" "c4_free S" and k: "k = card S + card E"
      and mx: "\<forall>S' :: (nat \<times> nat) set. S' \<subseteq> {0..<6} \<times> {0..<6} \<longrightarrow> c4_free S' \<longrightarrow> card S' \<le> card S"
      and E: "stars_outside S E" "irreducible_display r c S E"
      using \<open>k \<in> second_order_sizes r c\<close> unfolding second_order_sizes_def mem_Collect_eq by (elim exE conjE) (rule that)
    have "16 \<le> card S"
      using mx[rule_format, OF marks_25_grid c4_free_marks_25] unfolding card_marks_25 .
    then have "card S = 16"
      using c4_free_6_6_card_le[OF S] by simp
    from sixteen_marks_at_most_25[OF S this E] show ?thesis
      unfolding k .
  qed
  show mem: "25 \<in> second_order_sizes r c"
  proof -
    have mx: "\<forall>S' :: (nat \<times> nat) set. S' \<subseteq> {0..<6} \<times> {0..<6} \<longrightarrow> c4_free S' \<longrightarrow> card S' \<le> card marks_25"
      unfolding card_marks_25 by (intro allI impI) (rule c4_free_6_6_card_le)
    have sum: "25 = card marks_25 + card unions_25"
      unfolding card_marks_25 card_unions_25 by simp
    show ?thesis
      unfolding second_order_sizes_def mem_Collect_eq
      by (rule exI[of _ marks_25], rule exI[of _ unions_25], intro conjI)
        (rule sum marks_25_grid c4_free_marks_25 mx stars_25 irreducible_25[OF r c])+
  qed
  show fin: "finite (second_order_sizes r c)"
    by (rule finite_subset[of _ "{..25}"]) (use le in auto)
  show "Max (second_order_sizes r c) = 25"
    by (rule Max_eqI[OF fin le mem])
qed

end
