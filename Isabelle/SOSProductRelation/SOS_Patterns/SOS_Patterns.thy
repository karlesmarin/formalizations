(*  Title:      SOS_Patterns.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Three explicit reductions of sums of squares of bilinear forms (six to four, ten to nine, five to four)
    and their use through heredity.
*)

theory SOS_Patterns
  imports "SOS_Product_Relation.SOS_Product_Relation"
begin

text \<open>Explicit reductions used as cuts by an exact computer search for second
order Zarankiewicz numbers. The monomials are u of r c equal to x of r times y of
c. Pattern 1 turns six squares of monomial forms into four squares. Pattern 2 is
Lebedev, equation 21: ten squares become nine, with weight one half. The last
section links both patterns to the heredity lemma of the product relation
theory.\<close>

paragraph \<open>Idea.\<close>

text \<open>Each reduction is a polynomial identity: a sum of squares of bilinear forms equals a shorter one. Replacing a sub-sum by the shorter right-hand side, and keeping the other squares, shortens the whole sum.\<close>

paragraph \<open>Scope.\<close>

text \<open>The three identities are not new: the six-to-four reduction is the one of the note of Marín, Qi and Yu (arXiv:2611.19437), ten-to-nine is Lebedev's equation (21), and five-to-four is equation (8) of Xu and Yan (arXiv:2609.18429), also Lemma 2.9 of Qi and Cui. No lower bound on a number of squares is proved here, and the linear independence mentioned for five-to-four is not formalized.\<close>

paragraph \<open>Open.\<close>

text \<open>Proved, not yet understood: we have no common explanation of why these particular displays shorten; the identities are checked by expansion.\<close>

section \<open>Pattern 1: six squares equal four squares\<close>

text \<open>Six squares of monomial forms are four squares. Reason: after expansion the cross term $2 x_s x_t y_a y_c$ of the sixth square is redistributed between two of the new squares, and the other cross terms cancel.\<close>

theorem pattern_6_to_4:
  fixes xr xs xt ya yb yc :: real
  shows "(xr * ya)\<^sup>2 + (xr * yb)\<^sup>2 + (xs * yb)\<^sup>2 + (xs * yc)\<^sup>2 + (xt * ya)\<^sup>2
           + (xs * ya + xt * yc)\<^sup>2
       = (xs * yc + xt * ya)\<^sup>2 + (xt * yc)\<^sup>2 + (xr * ya + xs * yb)\<^sup>2
           + (xr * yb - xs * ya)\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

section \<open>Pattern 2: Lebedev equation 21, ten squares and nine squares\<close>

text \<open>The identity is stated as 2 L = R. Hence L is the sum of the nine squares
of the linear combinations in R, each scaled by one over the square root of two;
the theorem pattern\_10\_cut below states it so.\<close>

text \<open>Ten squares with weight one are nine squares with weight one half. Reason: expand both sides after substituting $p$; the cross terms cancel.\<close>

theorem pattern_10_to_9:
  fixes A B C D E u v w p :: real
  assumes p: "p = B * u + E * w"
  shows "2 * ((A * u)\<^sup>2 + (A * v)\<^sup>2 + (B * w)\<^sup>2 + (C * v)\<^sup>2 + (C * w)\<^sup>2 + (D * u)\<^sup>2
           + (D * w)\<^sup>2 + (A * w + E * v)\<^sup>2 + p\<^sup>2 + (B * v + C * u)\<^sup>2)
       = (A * u - B * v + C * w)\<^sup>2 + (A * u - D * w)\<^sup>2 + (A * w - B * v - C * u)\<^sup>2
         + (A * w + D * u + E * v)\<^sup>2 + (D * w - C * u)\<^sup>2 + (E * v - C * w - D * u)\<^sup>2
         + (A * v - C * v)\<^sup>2 + (A * v + p + B * w + C * v)\<^sup>2 + (B * w - p)\<^sup>2"
  unfolding p by (simp add: power2_eq_square algebra_simps)

section \<open>Pattern 3: five squares equal four squares\<close>

text \<open>The local identity of Xu and Yan, equation 8 of their paper on exact values of second order
Zarankiewicz numbers, also Lemma 2.9 of Qi and Cui on the second order augmented number. Rows x, y,
z and columns a, b, d are distinct; the two two-edges are xb with za and ya with zd, and the
singletons are xd, yb and yd. The ten cross products of the five displayed forms are linearly
independent, so this reduction is not a product relation.\<close>

text \<open>Five squares are four squares. Reason: expand both sides and compare the terms.\<close>

theorem pattern_5_to_4:
  fixes x y z a b d :: real
  shows "(x * b + z * a)\<^sup>2 + (y * a + z * d)\<^sup>2 + (x * d)\<^sup>2 + (y * b)\<^sup>2 + (y * d)\<^sup>2
       = (x * b + y * d + z * a)\<^sup>2 + (x * d - y * b)\<^sup>2 + (y * a)\<^sup>2 + (z * d)\<^sup>2"
  by (simp add: power2_eq_square algebra_simps)

section \<open>Heredity with an ambient family\<close>

text \<open>Heredity of the product relation theory asks the reduced squares to be
combinations of the class forms themselves. The cuts of the search reduce a
sub-sum to squares of linear forms in the monomials u, which in general are not
combinations of the class forms. The version below takes the combinations over
an ambient family h, in which every class form is linear.\<close>

text \<open>A sum of $m$ squares in an ambient family stays one after adding a form, with one square more. Reason: the added form is itself a linear combination of the ambient family.\<close>

lemma amb_step:
  fixes f :: "'n \<Rightarrow> 'x \<Rightarrow> real" and h :: "'j \<Rightarrow> 'x \<Rightarrow> real" and m :: nat
  assumes fin: "finite S" and t: "t \<notin> S"
    and lin: "\<forall>x. f t x = (\<Sum>j\<in>J. L j * h j x)"
    and hyp: "\<forall>x. (\<Sum>i\<in>S. (f i x)^2) = (\<Sum>k<m. (\<Sum>j\<in>J. B k j * h j x)^2)"
  shows "\<exists>B'. \<forall>x. (\<Sum>i\<in>insert t S. (f i x)^2)
      = (\<Sum>k<Suc m. (\<Sum>j\<in>J. B' k j * h j x)^2)"
proof -
  define B' where "B' = (\<lambda>k j. if k = m then L j else B k j)"
  have inner: "(\<Sum>j\<in>J. B' k j * h j x) = (\<Sum>j\<in>J. B k j * h j x)" if k: "k < m" for x k
  proof -
    from that have kne: "k \<noteq> m" by simp
    show "(\<Sum>j\<in>J. B' k j * h j x) = (\<Sum>j\<in>J. B k j * h j x)"
      unfolding B'_def by (simp add: kne)
  qed
  have top: "\<And>x. (\<Sum>j\<in>J. B' m j * h j x) = f t x"
    using lin unfolding B'_def by simp
  show ?thesis
  proof (rule exI[where x = B'], rule allI)
    fix x
    have "(\<Sum>k<Suc m. (\<Sum>j\<in>J. B' k j * h j x)^2)
        = (\<Sum>k<m. (\<Sum>j\<in>J. B k j * h j x)^2) + (f t x)^2"
      by (simp add: sum.lessThan_Suc inner top)
    moreover have "(\<Sum>i\<in>insert t S. (f i x)^2) = (f t x)^2 + (\<Sum>i\<in>S. (f i x)^2)"
      by (rule sum.insert[OF fin t])
    ultimately show "(\<Sum>i\<in>insert t S. (f i x)^2) = (\<Sum>k<Suc m. (\<Sum>j\<in>J. B' k j * h j x)^2)"
      using hyp by simp
  qed
qed

text \<open>The same for finitely many added forms. Reason: induction on the added set.\<close>

lemma amb_union:
  fixes f :: "'n \<Rightarrow> 'x \<Rightarrow> real" and h :: "'j \<Rightarrow> 'x \<Rightarrow> real" and m :: nat
  assumes finS: "finite S" and fin: "finite T" and dis: "T \<inter> S = {}"
    and lin: "\<And>i. i \<in> T \<Longrightarrow> \<exists>L. \<forall>x. f i x = (\<Sum>j\<in>J. L j * h j x)"
    and hyp: "\<forall>x. (\<Sum>i\<in>S. (f i x)^2) = (\<Sum>k<m. (\<Sum>j\<in>J. B k j * h j x)^2)"
  shows "\<exists>B. \<forall>x. (\<Sum>i\<in>S \<union> T. (f i x)^2)
      = (\<Sum>k<m + card T. (\<Sum>j\<in>J. B k j * h j x)^2)"
  using fin dis lin
proof (induction T rule: finite_induct)
  case empty
  show ?case using hyp by (intro exI[where x = B]) simp
next
  case (insert t T)
  have dT: "T \<inter> S = {}" using insert.prems(1) by auto
  have lT: "\<And>i. i \<in> T \<Longrightarrow> \<exists>L. \<forall>x. f i x = (\<Sum>j\<in>J. L j * h j x)"
    using insert.prems(2) by simp
  obtain B0 where B0: "\<forall>x. (\<Sum>i\<in>S \<union> T. (f i x)^2)
      = (\<Sum>k<m + card T. (\<Sum>j\<in>J. B0 k j * h j x)^2)"
    using insert.IH[OF dT lT] by blast
  have tn: "t \<notin> S \<union> T" using insert.prems(1) insert.hyps(2) by auto
  have fST: "finite (S \<union> T)" using finS insert.hyps(1) by simp
  obtain L where L: "\<forall>x. f t x = (\<Sum>j\<in>J. L j * h j x)"
    using insert.prems(2)[of t] by blast
  obtain B1 where B1: "\<forall>x. (\<Sum>i\<in>insert t (S \<union> T). (f i x)^2)
      = (\<Sum>k<Suc (m + card T). (\<Sum>j\<in>J. B1 k j * h j x)^2)"
    using amb_step[OF fST tn L B0] by blast
  have u: "S \<union> insert t T = insert t (S \<union> T)" by auto
  have c: "m + card (insert t T) = Suc (m + card T)" using insert.hyps by simp
  show ?case using B1 u c by (intro exI[where x = B1]) simp
qed

text \<open>If a sub-sum is a sum of $m$ squares, the whole sum is a sum of $m$ squares plus one for each remaining form. Reason: keep the other forms as they are; each is a linear combination of the ambient family.\<close>

theorem heredity_ambient:
  fixes f :: "'n \<Rightarrow> 'x \<Rightarrow> real" and h :: "'j \<Rightarrow> 'x \<Rightarrow> real" and m :: nat
  assumes fin: "finite A" and sub: "S \<subseteq> A"
    and lin: "\<And>i. i \<in> A \<Longrightarrow> \<exists>L. \<forall>x. f i x = (\<Sum>j\<in>J. L j * h j x)"
    and hyp: "\<exists>B. \<forall>x. (\<Sum>i\<in>S. (f i x)^2) = (\<Sum>k<m. (\<Sum>j\<in>J. B k j * h j x)^2)"
  shows "\<exists>B. \<forall>x. (\<Sum>i\<in>A. (f i x)^2)
      = (\<Sum>k<m + card (A - S). (\<Sum>j\<in>J. B k j * h j x)^2)"
proof -
  obtain B where B: "\<forall>x. (\<Sum>i\<in>S. (f i x)^2) = (\<Sum>k<m. (\<Sum>j\<in>J. B k j * h j x)^2)"
    using hyp by blast
  have finS: "finite S" using fin sub finite_subset by blast
  have finT: "finite (A - S)" using fin by simp
  have dis: "(A - S) \<inter> S = {}" by auto
  have lT: "\<And>i. i \<in> A - S \<Longrightarrow> \<exists>L. \<forall>x. f i x = (\<Sum>j\<in>J. L j * h j x)"
    using lin by auto
  from amb_union[OF finS finT dis lT B] obtain B2 where
    "\<forall>x. (\<Sum>i\<in>S \<union> (A - S). (f i x)^2) = (\<Sum>k<m + card (A - S). (\<Sum>j\<in>J. B2 k j * h j x)^2)"
    by blast
  moreover have "S \<union> (A - S) = A" using sub by auto
  ultimately show ?thesis by (intro exI[where x = B2]) simp
qed

text \<open>Zero squares can be appended. Reason: induction on their number.\<close>

lemma pad_squares:
  fixes h :: "'j \<Rightarrow> 'x \<Rightarrow> real" and m d :: nat
  shows "(\<Sum>k<m + d. (\<Sum>j\<in>J. (if k < m then B k j else 0) * h j x)^2)
       = (\<Sum>k<m. (\<Sum>j\<in>J. B k j * h j x)^2)"
proof (induction d)
  case 0
  show ?case by (auto intro!: sum.cong)
next
  case (Suc d)
  have "(\<Sum>k<m + Suc d. (\<Sum>j\<in>J. (if k < m then B k j else 0) * h j x)^2)
      = (\<Sum>k<m + d. (\<Sum>j\<in>J. (if k < m then B k j else 0) * h j x)^2)
        + (\<Sum>j\<in>J. (if m + d < m then B (m + d) j else 0) * h j x)^2"
    by (simp only: add_Suc_right sum.lessThan_Suc)
  then show ?case using Suc.IH by simp
qed

text \<open>A sum of $m$ squares is a sum of $n$ squares for every $n$ from $m$ on. Reason: pad with zeros.\<close>

lemma pad_to:
  fixes h :: "'j \<Rightarrow> 'x \<Rightarrow> real" and m n :: nat
  assumes le: "m \<le> n" and "\<forall>x. F x = (\<Sum>k<m. (\<Sum>j\<in>J. B k j * h j x)^2)"
  shows "\<exists>B'. \<forall>x. F x = (\<Sum>k<n. (\<Sum>j\<in>J. B' k j * h j x)^2)"
proof -
  obtain d where d: "n = m + d" using le by (auto simp: le_iff_add)
  show ?thesis
    using assms(2) d pad_squares[where m = m and d = d and J = J and B = B and h = h]
    by (intro exI[where x = "\<lambda>k j. if k < m then B k j else 0"]) simp
qed

section \<open>The class forms and the cuts\<close>

definition ind :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "ind a b = (if a = b then 1 else 0)"

text \<open>The monomial number j stands for the product of the variable j div 3 and
the variable c plus j mod 3, where c is the offset of the column variables.
For pattern 1 the variables are x of r, s, t at 0, 1, 2 and y of a, b, c at 3, 4,
5. For pattern 2 the rows A to E are at 0 to 4 and the columns u, v, w at 5 to 7.\<close>

definition hm :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "hm c j X = X (j div 3) * X (c + j mod 3)"

text \<open>The monomials of each index, written out. Reason: quotient and remainder by three.\<close>

lemma hm_vals:
  "hm c 0 X = X 0 * X c" "hm c 1 X = X 0 * X (c + 1)" "hm c 2 X = X 0 * X (c + 2)"
  "hm c 3 X = X 1 * X c" "hm c 4 X = X 1 * X (c + 1)" "hm c 5 X = X 1 * X (c + 2)"
  "hm c 6 X = X 2 * X c" "hm c 7 X = X 2 * X (c + 1)" "hm c 8 X = X 2 * X (c + 2)"
  "hm c 9 X = X 3 * X c" "hm c 10 X = X 3 * X (c + 1)" "hm c 11 X = X 3 * X (c + 2)"
  "hm c 12 X = X 4 * X c" "hm c 13 X = X 4 * X (c + 1)" "hm c 14 X = X 4 * X (c + 2)"
  by (simp_all add: hm_def)

text \<open>The same for indices written as successors. Reason: unfolding the definition.\<close>

lemma hm_suc:
  "hm c (Suc 0) X = X 0 * X (c + 1)" "hm c (Suc (Suc 0)) X = X 0 * X (c + 2)"
  by (simp_all add: hm_def)

text \<open>A sum of four terms written out. Reason: unfolding the sum.\<close>

lemma s4: "(\<Sum>k<(4::nat). F k) = F 0 + F 1 + F 2 + F 3"
  by (simp add: numeral_eq_Suc sum.lessThan_Suc)

text \<open>A sum of six terms written out. Reason: unfolding the sum.\<close>

lemma s6: "(\<Sum>k<(6::nat). F k) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5"
  by (simp add: numeral_eq_Suc sum.lessThan_Suc)

text \<open>A sum of nine terms written out. Reason: unfolding the sum.\<close>

lemma s9: "(\<Sum>k<(9::nat). F k) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8"
  by (simp add: numeral_eq_Suc sum.lessThan_Suc)

text \<open>A sum of ten terms written out. Reason: unfolding the sum.\<close>

lemma s10: "(\<Sum>k<(10::nat). F k) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9"
  by (simp add: numeral_eq_Suc sum.lessThan_Suc)

text \<open>A sum of fifteen terms written out. Reason: unfolding the sum.\<close>

lemma s15: "(\<Sum>k<(15::nat). F k) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9
    + F 10 + F 11 + F 12 + F 13 + F 14"
  by (simp add: numeral_eq_Suc sum.lessThan_Suc)

subsection \<open>Pattern 1\<close>

text \<open>Row r is variable 0, s is 1, t is 2; column a is 3, b is 4, c is 5. The
nine monomials are numbered 3 r + c: x of r y of a is 0, r b is 1, s a is 3,
s b is 4, s c is 5, t a is 6, t c is 8. The six class forms are x of r y of a,
x of r y of b, x of s y of b, x of s y of c, x of t y of a, and
x of s y of a plus x of t y of c.\<close>

definition L1 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "L1 i j = (if i = 0 then ind j 0 else if i = 1 then ind j 1 else if i = 2 then ind j 4
     else if i = 3 then ind j 5 else if i = 4 then ind j 6 else ind j 3 + ind j 8)"

definition f1 :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "f1 i X = (\<Sum>j<9. L1 i j * hm 3 j X)"

text \<open>The four reduced squares: xs yc + xt ya, xt yc, xr ya + xs yb and
xr yb - xs ya, as linear forms in the monomials.\<close>

definition G1 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "G1 k j = (if k = 0 then ind j 5 + ind j 6 else if k = 1 then ind j 8
     else if k = 2 then ind j 0 + ind j 4 else if k = 3 then ind j 1 - ind j 3 else 0)"

text \<open>The six class forms written out. Reason: only the monomials with nonzero coefficient survive.\<close>

lemma f1_explicit:
  "f1 0 X = X 0 * X 3" "f1 1 X = X 0 * X 4" "f1 2 X = X 1 * X 4"
  "f1 3 X = X 1 * X 5" "f1 4 X = X 2 * X 3" "f1 5 X = X 1 * X 3 + X 2 * X 5"
  by (simp_all add: f1_def L1_def ind_def hm_vals hm_suc s9)

text \<open>The four reduced forms written out. Reason: only the monomials with nonzero coefficient survive.\<close>

lemma g1_rows:
  "(\<Sum>j<9. G1 0 j * hm 3 j X) = X 1 * X 5 + X 2 * X 3"
  "(\<Sum>j<9. G1 1 j * hm 3 j X) = X 2 * X 5"
  "(\<Sum>j<9. G1 2 j * hm 3 j X) = X 0 * X 3 + X 1 * X 4"
  "(\<Sum>j<9. G1 3 j * hm 3 j X) = X 0 * X 4 - X 1 * X 3"
  by (simp_all add: G1_def ind_def hm_vals hm_suc s9 algebra_simps)

text \<open>Pattern 1 in the language of the monomial forms. Reason: it is the identity above after writing out both sides.\<close>

theorem pattern_6_cut:
  "\<forall>X. (\<Sum>i<6. (f1 i X)^2) = (\<Sum>k<4. (\<Sum>j<9. G1 k j * hm 3 j X)^2)"
proof
  fix X :: "nat \<Rightarrow> real"
  have id: "(X 0 * X 3)\<^sup>2 + (X 0 * X 4)\<^sup>2 + (X 1 * X 4)\<^sup>2 + (X 1 * X 5)\<^sup>2 + (X 2 * X 3)\<^sup>2
      + (X 1 * X 3 + X 2 * X 5)\<^sup>2
    = (X 1 * X 5 + X 2 * X 3)\<^sup>2 + (X 2 * X 5)\<^sup>2 + (X 0 * X 3 + X 1 * X 4)\<^sup>2
      + (X 0 * X 4 - X 1 * X 3)\<^sup>2"
    by (rule pattern_6_to_4)
  show "(\<Sum>i<6. (f1 i X)^2) = (\<Sum>k<4. (\<Sum>j<9. G1 k j * hm 3 j X)^2)"
    unfolding s4 s6 g1_rows f1_explicit using id by simp
qed

text \<open>Heredity for a family of N' squares of class forms containing the six of
pattern 1 as a sub-sum (indices below 6): the whole family is a sum of N' minus 2
squares of linear forms in the monomials. Note: N' minus 2, one better than the
N' minus 1 of the heredity lemma, because pattern 1 saves two squares.\<close>

text \<open>A family containing the six forms needs two squares fewer. Reason: heredity applied to pattern 1, whose reduced squares are linear in the monomials.\<close>

theorem pattern_6_heredity:
  fixes f :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real"
  assumes fin: "finite A" and sub: "{..<6} \<subseteq> A"
    and same: "\<And>i. i < 6 \<Longrightarrow> f i = f1 i"
    and lin: "\<And>i. i \<in> A \<Longrightarrow> \<exists>L. \<forall>X. f i X = (\<Sum>j<9. L j * hm 3 j X)"
  shows "\<exists>B. \<forall>X. (\<Sum>i\<in>A. (f i X)^2) = (\<Sum>k<card A - 2. (\<Sum>j<9. B k j * hm 3 j X)^2)"
proof -
  have hyp: "\<exists>B. \<forall>X. (\<Sum>i\<in>{..<6}. (f i X)^2) = (\<Sum>k<(4::nat). (\<Sum>j<9. B k j * hm 3 j X)^2)"
  proof (rule exI[where x = G1], rule allI)
    fix X :: "nat \<Rightarrow> real"
    have "(\<Sum>i\<in>{..<6}. (f i X)^2) = (\<Sum>i<6. (f1 i X)^2)"
      using same by (intro sum.cong) auto
    then show "(\<Sum>i\<in>{..<6}. (f i X)^2) = (\<Sum>k<4. (\<Sum>j<9. G1 k j * hm 3 j X)^2)"
      by (rule trans[OF _ spec[OF pattern_6_cut]])
  qed
  obtain B where B: "\<forall>X. (\<Sum>i\<in>A. (f i X)^2)
      = (\<Sum>k<4 + card (A - {..<6}). (\<Sum>j<9. B k j * hm 3 j X)^2)"
    using heredity_ambient[OF fin sub lin hyp] by blast
  have c: "card (A - {..<6}) = card A - card {..<(6::nat)}"
    by (rule card_Diff_subset[OF finite_lessThan sub])
  have c6: "card {..<(6::nat)} \<le> card A" by (rule card_mono[OF fin sub])
  have e: "4 + card (A - {..<6}) = card A - 2" using c c6 by simp
  show ?thesis by (rule exI[where x = B]) (subst e[symmetric], rule B)
qed

text \<open>The heredity lemma of the product relation theory asks the reduced squares to be combinations of the class forms, which the square $x_t y_c$ is not. Its count $N' - 1$ still follows from the version above by padding with a zero square; the reduced squares are linear forms in the monomials.\<close>

text \<open>The weaker count with one square less. Reason: pad the previous result with a zero square.\<close>

corollary pattern_6_heredity_minus_one:
  fixes f :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real"
  assumes fin: "finite A" and sub: "{..<6} \<subseteq> A"
    and same: "\<And>i. i < 6 \<Longrightarrow> f i = f1 i"
    and lin: "\<And>i. i \<in> A \<Longrightarrow> \<exists>L. \<forall>X. f i X = (\<Sum>j<9. L j * hm 3 j X)"
  shows "\<exists>B. \<forall>X. (\<Sum>i\<in>A. (f i X)^2) = (\<Sum>k<card A - 1. (\<Sum>j<9. B k j * hm 3 j X)^2)"
proof -
  obtain B where B: "\<forall>X. (\<Sum>i\<in>A. (f i X)^2) = (\<Sum>k<card A - 2. (\<Sum>j<9. B k j * hm 3 j X)^2)"
    using pattern_6_heredity[OF assms] by blast
  have le: "card A - 2 \<le> card A - 1" by simp
  show ?thesis
    by (rule pad_to[where F = "\<lambda>X. \<Sum>i\<in>A. (f i X)^2" and J = "{..<9}" and h = "hm 3",
        OF le B])
qed

subsection \<open>Pattern 2\<close>

text \<open>Rows A to E are variables 0 to 4, columns u, v, w are 5 to 7. The fifteen
monomials are numbered 3 r + c: Au 0, Av 1, Aw 2, Bu 3, Bv 4, Bw 5, Cu 6, Cv 7,
Cw 8, Du 9, Dv 10, Dw 11, Eu 12, Ev 13, Ew 14. The ten class forms of the left
side: Au, Av, Bw, Cv, Cw, Du, Dw, Aw plus Ev, p equal to Bu plus Ew, and Bv plus
Cu.\<close>

definition L2 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "L2 i j = (if i = 0 then ind j 0 else if i = 1 then ind j 1 else if i = 2 then ind j 5
     else if i = 3 then ind j 7 else if i = 4 then ind j 8 else if i = 5 then ind j 9
     else if i = 6 then ind j 11 else if i = 7 then ind j 2 + ind j 13
     else if i = 8 then ind j 3 + ind j 14 else ind j 4 + ind j 6)"

definition f2 :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "f2 i X = (\<Sum>j<15. L2 i j * hm 5 j X)"

text \<open>The nine forms of the right side, before scaling by one over the square
root of two.\<close>

definition C2 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "C2 k j = (if k = 0 then ind j 0 - ind j 4 + ind j 8
     else if k = 1 then ind j 0 - ind j 11
     else if k = 2 then ind j 2 - ind j 4 - ind j 6
     else if k = 3 then ind j 2 + ind j 9 + ind j 13
     else if k = 4 then ind j 11 - ind j 6
     else if k = 5 then ind j 13 - ind j 8 - ind j 9
     else if k = 6 then ind j 1 - ind j 7
     else if k = 7 then ind j 1 + ind j 3 + ind j 14 + ind j 5 + ind j 7
     else if k = 8 then ind j 5 - ind j 3 - ind j 14 else 0)"

definition G2 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "G2 k j = C2 k j / sqrt 2"

text \<open>The ten class forms written out. Reason: only the monomials with nonzero coefficient survive.\<close>

lemma f2_explicit:
  "f2 0 X = X 0 * X 5" "f2 1 X = X 0 * X 6" "f2 2 X = X 1 * X 7"
  "f2 3 X = X 2 * X 6" "f2 4 X = X 2 * X 7" "f2 5 X = X 3 * X 5"
  "f2 6 X = X 3 * X 7" "f2 7 X = X 0 * X 7 + X 4 * X 6"
  "f2 8 X = X 1 * X 5 + X 4 * X 7" "f2 9 X = X 1 * X 6 + X 2 * X 5"
  by (simp_all add: f2_def L2_def ind_def hm_vals hm_suc s15)

text \<open>The nine reduced forms written out. Reason: only the monomials with nonzero coefficient survive.\<close>

lemma c2_rows:
  "(\<Sum>j<15. C2 0 j * hm 5 j X) = X 0 * X 5 - X 1 * X 6 + X 2 * X 7"
  "(\<Sum>j<15. C2 1 j * hm 5 j X) = X 0 * X 5 - X 3 * X 7"
  "(\<Sum>j<15. C2 2 j * hm 5 j X) = X 0 * X 7 - X 1 * X 6 - X 2 * X 5"
  "(\<Sum>j<15. C2 3 j * hm 5 j X) = X 0 * X 7 + X 3 * X 5 + X 4 * X 6"
  "(\<Sum>j<15. C2 4 j * hm 5 j X) = X 3 * X 7 - X 2 * X 5"
  "(\<Sum>j<15. C2 5 j * hm 5 j X) = X 4 * X 6 - X 2 * X 7 - X 3 * X 5"
  "(\<Sum>j<15. C2 6 j * hm 5 j X) = X 0 * X 6 - X 2 * X 6"
  "(\<Sum>j<15. C2 7 j * hm 5 j X)
     = X 0 * X 6 + X 1 * X 5 + X 1 * X 7 + X 2 * X 6 + X 4 * X 7"
  "(\<Sum>j<15. C2 8 j * hm 5 j X) = X 1 * X 7 - X 1 * X 5 - X 4 * X 7"
  by (simp_all add: C2_def ind_def hm_vals hm_suc s15 algebra_simps)

text \<open>Twice the ten squares are nine squares. Reason: expansion.\<close>

lemma pattern_10_cut_half:
  "\<forall>X. 2 * (\<Sum>i<10. (f2 i X)^2) = (\<Sum>k<9. (\<Sum>j<15. C2 k j * hm 5 j X)^2)"
proof
  fix X :: "nat \<Rightarrow> real"
  have id: "2 * ((X 0 * X 5)\<^sup>2 + (X 0 * X 6)\<^sup>2 + (X 1 * X 7)\<^sup>2 + (X 2 * X 6)\<^sup>2 + (X 2 * X 7)\<^sup>2
        + (X 3 * X 5)\<^sup>2 + (X 3 * X 7)\<^sup>2 + (X 0 * X 7 + X 4 * X 6)\<^sup>2
        + (X 1 * X 5 + X 4 * X 7)\<^sup>2 + (X 1 * X 6 + X 2 * X 5)\<^sup>2)
    = (X 0 * X 5 - X 1 * X 6 + X 2 * X 7)\<^sup>2 + (X 0 * X 5 - X 3 * X 7)\<^sup>2
      + (X 0 * X 7 - X 1 * X 6 - X 2 * X 5)\<^sup>2 + (X 0 * X 7 + X 3 * X 5 + X 4 * X 6)\<^sup>2
      + (X 3 * X 7 - X 2 * X 5)\<^sup>2 + (X 4 * X 6 - X 2 * X 7 - X 3 * X 5)\<^sup>2
      + (X 0 * X 6 - X 2 * X 6)\<^sup>2
      + (X 0 * X 6 + X 1 * X 5 + X 1 * X 7 + X 2 * X 6 + X 4 * X 7)\<^sup>2
      + (X 1 * X 7 - X 1 * X 5 - X 4 * X 7)\<^sup>2"
    by (simp add: power2_eq_square algebra_simps)
  show "2 * (\<Sum>i<10. (f2 i X)^2) = (\<Sum>k<9. (\<Sum>j<15. C2 k j * hm 5 j X)^2)"
    unfolding s9 s10 c2_rows f2_explicit using id by simp
qed

text \<open>Ten squares are nine squares. Reason: divide the nine forms by the square root of two in the previous lemma.\<close>

theorem pattern_10_cut:
  "\<forall>X. (\<Sum>i<10. (f2 i X)^2) = (\<Sum>k<9. (\<Sum>j<15. G2 k j * hm 5 j X)^2)"
proof
  fix X :: "nat \<Rightarrow> real"
  have s2: "(sqrt 2)^2 = (2::real)" by simp
  have step: "(\<Sum>j<15. G2 k j * hm 5 j X)^2 = (\<Sum>j<15. C2 k j * hm 5 j X)^2 / 2" for k
  proof -
    have "(\<Sum>j<15. G2 k j * hm 5 j X) = (\<Sum>j<15. C2 k j * hm 5 j X) / sqrt 2"
      unfolding G2_def by (simp add: sum_divide_distrib)
    then show "(\<Sum>j<15. G2 k j * hm 5 j X)^2 = (\<Sum>j<15. C2 k j * hm 5 j X)^2 / 2"
      by (simp add: power_divide)
  qed
  have "(\<Sum>k<9. (\<Sum>j<15. G2 k j * hm 5 j X)^2) = (\<Sum>k<9. (\<Sum>j<15. C2 k j * hm 5 j X)^2) / 2"
    by (simp add: step sum_divide_distrib)
  then show "(\<Sum>i<10. (f2 i X)^2) = (\<Sum>k<9. (\<Sum>j<15. G2 k j * hm 5 j X)^2)"
    using spec[OF pattern_10_cut_half, of X] by linarith
qed

text \<open>A family containing the ten forms needs one square fewer. Reason: heredity applied to pattern 2.\<close>

theorem pattern_10_heredity:
  fixes f :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real"
  assumes fin: "finite A" and sub: "{..<10} \<subseteq> A"
    and same: "\<And>i. i < 10 \<Longrightarrow> f i = f2 i"
    and lin: "\<And>i. i \<in> A \<Longrightarrow> \<exists>L. \<forall>X. f i X = (\<Sum>j<15. L j * hm 5 j X)"
  shows "\<exists>B. \<forall>X. (\<Sum>i\<in>A. (f i X)^2) = (\<Sum>k<card A - 1. (\<Sum>j<15. B k j * hm 5 j X)^2)"
proof -
  have hyp: "\<exists>B. \<forall>X. (\<Sum>i\<in>{..<10}. (f i X)^2) = (\<Sum>k<(9::nat). (\<Sum>j<15. B k j * hm 5 j X)^2)"
  proof (rule exI[where x = G2], rule allI)
    fix X :: "nat \<Rightarrow> real"
    have "(\<Sum>i\<in>{..<10}. (f i X)^2) = (\<Sum>i<10. (f2 i X)^2)"
      using same by (intro sum.cong) auto
    then show "(\<Sum>i\<in>{..<10}. (f i X)^2) = (\<Sum>k<9. (\<Sum>j<15. G2 k j * hm 5 j X)^2)"
      by (rule trans[OF _ spec[OF pattern_10_cut]])
  qed
  obtain B where B: "\<forall>X. (\<Sum>i\<in>A. (f i X)^2)
      = (\<Sum>k<9 + card (A - {..<10}). (\<Sum>j<15. B k j * hm 5 j X)^2)"
    using heredity_ambient[OF fin sub lin hyp] by blast
  have c: "card (A - {..<10}) = card A - card {..<(10::nat)}"
    by (rule card_Diff_subset[OF finite_lessThan sub])
  have c10: "card {..<(10::nat)} \<le> card A" by (rule card_mono[OF fin sub])
  have e: "9 + card (A - {..<10}) = card A - 1" using c c10 by simp
  show ?thesis by (rule exI[where x = B]) (subst e[symmetric], rule B)
qed

end
