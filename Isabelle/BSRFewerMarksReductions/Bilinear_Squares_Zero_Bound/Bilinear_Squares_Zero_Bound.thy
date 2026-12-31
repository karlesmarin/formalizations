(*  Title:      Bilinear_Squares_Zero_Bound.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A sum of squares of bilinear forms on real^m x real^(k+1) that vanishes at a point away
   from the axes needs at most m - 1 squares more than sums of squares on real^m x real^k.
*)

section \<open>Removing a column at a zero\<close>

theory Bilinear_Squares_Zero_Bound
  imports "Bilinear_Squares_Bounds.Bilinear_Zero_Point"
begin

paragraph \<open>Idea.\<close>

text \<open>At a zero \<open>(x0, y0)\<close> the sum splits into \<open>m - 1\<close> squares and a sum of squares that vanishes for \<open>y = y0\<close>. The second sum depends only on \<open>y\<close> modulo the line through \<open>y0\<close>, so it is a sum of squares with one column less.\<close>

paragraph \<open>Scope.\<close>

text \<open>The theorem needs a zero with \<open>x0 \<noteq> 0\<close> and \<open>y0 \<noteq> 0\<close>. It gives no bound for sums of squares that are positive away from the axes.\<close>

paragraph \<open>Open.\<close>

text \<open>Does the same bound hold for sums of squares without such a zero?\<close>

definition bilinear_squares_suffice ::
  "'m::finite itself \<Rightarrow> 'k::finite itself \<Rightarrow> nat \<Rightarrow> bool" where
  "bilinear_squares_suffice _ _ R \<longleftrightarrow>
     (\<forall>s (l :: nat \<Rightarrow> real^'m \<Rightarrow> real^'k \<Rightarrow> real). (\<forall>i<s. bilinear (l i)) \<longrightarrow>
        (\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'k \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
           (\<forall>x y. (\<Sum>t<R. (g t x y)\<^sup>2) = (\<Sum>i<s. (l i x y)\<^sup>2))))"

text \<open>A sum over an initial segment splits into two.
  Reason: induction on the length of the second part.\<close>

lemma sum_lessThan_add:
  fixes F :: "nat \<Rightarrow> real"
  shows "(\<Sum>t<a + b. F t) = (\<Sum>t<a. F t) + (\<Sum>t<b. F (a + t))"
  by (induction b) (simp_all add: add.assoc)

text \<open>Forms that vanish on the slice \<open>y = y0\<close> only see the class of \<open>y\<close> modulo \<open>y0\<close>.
  Reason: \<open>P\<close> is the orthogonal projection along \<open>y0\<close> followed by an identification of the hyperplane orthogonal to \<open>y0\<close> with \<open>real^'k\<close>, and \<open>E\<close> is the inverse identification. The hypothesis \<open>y0 \<noteq> 0\<close> makes the hyperplane lose exactly one dimension.\<close>

lemma quotient_by_line:
  fixes y0 :: "real^'n::finite"
  assumes card: "CARD('n) = CARD('k::finite) + 1" and y0: "y0 \<noteq> 0"
  obtains P :: "real^'n \<Rightarrow> real^'k" and E :: "real^'k \<Rightarrow> real^'n"
  where "linear P" "linear E" "\<And>y. \<exists>c. E (P y) = y - c *\<^sub>R y0"
proof -
  define H where "H = {y :: real^'n. y0 \<bullet> y = 0}"
  have H: "subspace H"
    unfolding H_def by (rule subspace_hyperplane)
  have "dim H = dim (UNIV :: (real^'k) set)"
    unfolding H_def using dim_hyperplane[OF y0] card by simp
  then obtain f :: "real^'n \<Rightarrow> real^'k" and E :: "real^'k \<Rightarrow> real^'n"
    where f: "linear f" and E: "linear E" and inv: "\<And>y. y \<in> H \<Longrightarrow> E (f y) = y"
    using isometries_subspaces[OF H subspace_UNIV] by metis
  define c where "c y = (y0 \<bullet> y) / (y0 \<bullet> y0)" for y
  define P where "P y = f (y - c y *\<^sub>R y0)" for y
  have "y - c y *\<^sub>R y0 \<in> H" for y
    using y0 by (simp add: H_def c_def inner_diff_right)
  then have EP: "E (P y) = y - c y *\<^sub>R y0" for y
    unfolding P_def by (rule inv)
  have "linear (\<lambda>y. y - c y *\<^sub>R y0)"
    by (intro linearI)
      (simp_all add: c_def inner_add_right add_divide_distrib scaleR_add_left algebra_simps)
  then have "linear P"
    using linear_compose[OF _ f] unfolding P_def[abs_def] o_def by blast
  then show ?thesis
    using that E EP by blast
qed

text \<open>At a zero away from the axes, one column costs at most \<open>m - 1\<close> squares.
  Reason: the first \<open>m - 1\<close> squares come from the theorem on zeros. The remaining forms vanish for \<open>y = y0\<close>, so they are forms on \<open>real^'k\<close> composed with \<open>P\<close>, where \<open>R\<close> squares suffice.\<close>

theorem sum_squares_zero_bound:
  fixes l :: "nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes card: "CARD('n) = CARD('k::finite) + 1"
    and l: "\<And>i. i < s \<Longrightarrow> bilinear (l i)"
    and x0: "x0 \<noteq> 0" and y0: "y0 \<noteq> 0" and zero: "(\<Sum>i<s. (l i x0 y0)\<^sup>2) = 0"
    and R: "bilinear_squares_suffice TYPE('m) TYPE('k) R"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<CARD('m) - 1 + R. (g t x y)\<^sup>2) = (\<Sum>i<s. (l i x y)\<^sup>2))"
proof -
  obtain g h :: "nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" and r
    where g: "\<And>t. bilinear (g t)" and h: "\<And>t. bilinear (h t)" and h0: "\<And>t x. h t x y0 = 0"
      and eq: "\<And>x y. (\<Sum>i<s. (l i x y)\<^sup>2) = (\<Sum>t<CARD('m) - 1. (g t x y)\<^sup>2) + (\<Sum>t<r. (h t x y)\<^sup>2)"
    using sum_squares_vanishing_at_point[where l = l and s = s, OF l x0 zero] by blast
  obtain P :: "real^'n \<Rightarrow> real^'k" and E :: "real^'k \<Rightarrow> real^'n"
    where P: "linear P" and E: "linear E" and EP: "\<And>y. \<exists>c. E (P y) = y - c *\<^sub>R y0"
    using quotient_by_line[OF card y0] by blast
  have hy: "linear (\<lambda>y. h t x y)" and hx: "linear (\<lambda>x. h t x y)" for t x y
    using h[of t] by (simp_all add: bilinear_def)
  have hEP: "h t x (E (P y)) = h t x y" for t x y
  proof -
    obtain c where "E (P y) = y - c *\<^sub>R y0"
      using EP by blast
    then show ?thesis
      by (simp add: linear_diff[OF hy] linear_scale[OF hy] h0)
  qed
  define h' where "h' t x v = h t x (E v)" for t x v
  have "bilinear (h' t)" for t
    using linear_compose[OF E hy] hx unfolding bilinear_def h'_def o_def by blast
  then obtain g' :: "nat \<Rightarrow> real^'m \<Rightarrow> real^'k \<Rightarrow> real" where g': "\<And>t. bilinear (g' t)"
    and eq': "\<And>x v. (\<Sum>t<R. (g' t x v)\<^sup>2) = (\<Sum>t<r. (h' t x v)\<^sup>2)"
    using R[unfolded bilinear_squares_suffice_def, rule_format, of r h'] by blast
  define G where "G t x y =
      (if t < CARD('m) - 1 then g t x y else g' (t - (CARD('m) - 1)) x (P y))" for t x y
  have "bilinear (G t)" for t
  proof (cases "t < CARD('m) - 1")
    case True
    then show ?thesis
      using g[of t] by (simp add: G_def[abs_def])
  next
    case False
    define j where "j = t - (CARD('m) - 1)"
    have "linear (\<lambda>y. g' j x (P y))" for x
      using linear_compose[OF P, of "g' j x"] g'[of j] by (simp add: bilinear_def o_def)
    then show ?thesis
      using False g'[of j] by (simp add: G_def[abs_def] j_def bilinear_def)
  qed
  moreover have "(\<Sum>t<CARD('m) - 1 + R. (G t x y)\<^sup>2) = (\<Sum>i<s. (l i x y)\<^sup>2)" for x y
  proof -
    define a where "a = CARD('m) - 1"
    have low: "G t x y = g t x y" if "t < a" for t
      using that by (simp add: G_def a_def)
    have high: "G (a + t) x y = g' t x (P y)" for t
      unfolding G_def a_def[symmetric] by simp
    have "(\<Sum>t<CARD('m) - 1 + R. (G t x y)\<^sup>2)
        = (\<Sum>t<CARD('m) - 1. (g t x y)\<^sup>2) + (\<Sum>t<R. (g' t x (P y))\<^sup>2)"
      unfolding a_def[symmetric] sum_lessThan_add by (simp add: low high)
    also have "(\<Sum>t<R. (g' t x (P y))\<^sup>2) = (\<Sum>t<r. (h t x y)\<^sup>2)"
      unfolding eq' by (simp add: h'_def hEP)
    finally show ?thesis
      by (simp add: eq)
  qed
  ultimately show ?thesis
    by blast
qed

end
