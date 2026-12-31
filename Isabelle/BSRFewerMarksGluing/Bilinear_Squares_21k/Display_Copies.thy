(*  Title:      Display_Copies.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Twisted copies of a display with a unique Gram matrix need as many squares as all their
   forms together.
*)

section \<open>Twisted copies of a block\<close>

theory Display_Copies
  imports Cross_Certificate
begin

paragraph \<open>Idea.\<close>

text \<open>Each copy of the block has its own variables \<open>x\<close> and sees the common variables \<open>b\<close> through a different twist. Uniqueness of the Gram matrix gives \<open>s\<close> orthonormal vectors for each copy, and the independence of the products makes the vectors of different copies orthogonal.\<close>

paragraph \<open>Scope.\<close>

text \<open>The bound is for this form only. The size \<open>N\<close> of the twist exists for each finite number of copies and is not computed.\<close>

paragraph \<open>Open.\<close>

text \<open>Can one size \<open>N\<close> serve for every number of copies?\<close>

text \<open>
  The form has one copy of the block \<open>f\<close> for each element \<open>p\<close> of the finite type \<open>'k\<close>, in the
  variables \<open>X $ p\<close>, with the common variables \<open>b\<close> changed by a twist of size proportional to the
  number of \<open>p\<close>.

  Gluing two blocks without a twist is, for displays with five columns, Lemma 9.1 of Ouyang, Qi
  and Yu, arXiv:2611.13858. Nothing here is claimed as new.
\<close>

definition copies_form ::
  "(nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> (real^'n \<Rightarrow> real^'n) \<Rightarrow> nat
     \<Rightarrow> real^'m^'k::finite \<Rightarrow> real^'n \<Rightarrow> real" where
  "copies_form f s T N X b = (\<Sum>p\<in>UNIV. \<Sum>i<s.
     (f i (X $ p) (twist T (real (to_nat_on (UNIV :: 'k set) p * N)) b))\<^sup>2)"

text \<open>The form of the copies is a sum of \<open>s * CARD('k)\<close> squares. Reason: it is written as such a sum, and the change of \<open>b\<close> keeps each form bilinear.\<close>

lemma copies_form_sum_of_squares:
  fixes f :: "nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes f: "\<And>i. i < s \<Longrightarrow> bilinear (f i)" and T: "linear T"
  shows "\<exists>w :: nat \<Rightarrow> real^'m^'k::finite \<Rightarrow> real^'n \<Rightarrow> real.
      (\<forall>t < s * CARD('k). bilinear (w t)) \<and>
      (\<forall>X b. (\<Sum>t < s * CARD('k). (w t X b)\<^sup>2) = copies_form f s T N X b)"
proof -
  let ?I = "(UNIV :: 'k set) \<times> {..<s}"
  have "card ?I = s * CARD('k)"
    by (simp add: card_cartesian_product)
  moreover obtain h where "bij_betw h {0..<card ?I} ?I"
    using ex_bij_betw_nat_finite[of ?I] by auto
  ultimately have h: "bij_betw h {..<s * CARD('k)} ?I"
    by (simp only: atLeast0LessThan)
  define g where "g z X b = f (snd z) (X $ fst z)
      (twist T (real (to_nat_on (UNIV :: 'k set) (fst z) * N)) b)"
    for z :: "'k \<times> nat" and X :: "real^'m^'k" and b
  have "bilinear (g (h t))" if "t < s * CARD('k)" for t
  proof -
    have "h t \<in> ?I"
      using h that bij_betwE by blast
    then have i: "snd (h t) < s"
      by auto
    have X: "linear (\<lambda>X :: real^'m^'k. X $ fst (h t))"
      by (intro linearI) simp_all
    have b: "linear (twist T (real (to_nat_on (UNIV :: 'k set) (fst (h t)) * N)))"
      by (rule linear_twist[OF T])
    have "linear (\<lambda>X :: real^'m^'k. g (h t) X c)" for c
      using linear_compose[OF X, of "\<lambda>x. f (snd (h t)) x
          (twist T (real (to_nat_on (UNIV :: 'k set) (fst (h t)) * N)) c)"] f[OF i]
      unfolding g_def bilinear_def o_def by blast
    moreover have "linear (\<lambda>c. g (h t) X c)" for X
      using linear_compose[OF b, of "f (snd (h t)) (X $ fst (h t))"] f[OF i]
      unfolding g_def bilinear_def o_def by blast
    ultimately show ?thesis
      unfolding bilinear_def by blast
  qed
  moreover have "(\<Sum>t < s * CARD('k). (g (h t) X b)\<^sup>2) = copies_form f s T N X b" for X b
  proof -
    have "(\<Sum>t < s * CARD('k). (g (h t) X b)\<^sup>2) = (\<Sum>z\<in>?I. (g z X b)\<^sup>2)"
      by (rule sum.reindex_bij_betw[OF h])
    then show ?thesis
      by (simp add: copies_form_def g_def sum.cartesian_product case_prod_unfold)
  qed
  ultimately show ?thesis
    by (intro exI[of _ "\<lambda>t. g (h t)"]) blast
qed

text \<open>No sum of fewer squares gives the form of the copies. Reason: restricted to one copy the form is the block, up to an invertible change of \<open>b\<close>, and restricted to two copies it is the sum of both. The theorem on twisted copies of the parent session then gives \<open>s\<close> orthonormal vectors for each copy, orthogonal between copies.\<close>

theorem copies_need_all_squares:
  fixes f :: "nat \<Rightarrow> real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
    and T :: "real^'n \<Rightarrow> real^'n"
  assumes f: "\<And>i. i < s \<Longrightarrow> bilinear (f i)"
    and gram: "\<And>K. unique_gram K s f"
    and T: "linear T" and TT: "\<And>b. T (T b) = 0"
    and cross: "cross_independent s f s (\<lambda>j x b. f j x (twist T 1 b))"
  shows "\<exists>N>0. \<forall>K (w :: nat \<Rightarrow> real^'m^'k::finite \<Rightarrow> real^'n \<Rightarrow> real).
      (\<forall>t<K. bilinear (w t)) \<longrightarrow>
      (\<forall>X b. (\<Sum>t<K. (w t X b)\<^sup>2) = copies_form f s T N X b) \<longrightarrow>
      s * CARD('k) \<le> K"
proof -
  obtain N where N: "0 < N" and glue: "\<And>m K (w :: nat \<Rightarrow> real^'m^'k \<Rightarrow> real^'n \<Rightarrow> real)
      (e :: nat \<Rightarrow> real^'m \<Rightarrow> real^'m^'k).
      unique_gram K s f \<Longrightarrow>
      (\<forall>k<K. bilinear (w k)) \<Longrightarrow>
      (\<forall>p<m. linear (e p)) \<Longrightarrow>
      (\<forall>p<m. \<forall>x b. (\<Sum>k<K. (w k (e p x) b)\<^sup>2) = (\<Sum>i<s. (f i x (twist T (real (p * N)) b))\<^sup>2)) \<Longrightarrow>
      (\<forall>p<m. \<forall>q<m. p \<noteq> q \<longrightarrow> (\<forall>x z b. (\<Sum>k<K. (w k (e p x + e q z) b)\<^sup>2)
          = (\<Sum>i<s. (f i x (twist T (real (p * N)) b))\<^sup>2)
            + (\<Sum>i<s. (f i z (twist T (real (q * N)) b))\<^sup>2))) \<Longrightarrow>
      m * s \<le> K"
    using bilinear_squares_twisted_copies[where f = f and s = s and A = T, OF f T TT cross]
    by blast
  have "s * CARD('k) \<le> K"
    if w: "\<forall>t<K. bilinear (w t)"
      and sq: "\<forall>X b. (\<Sum>t<K. (w t X b)\<^sup>2) = copies_form f s T N X b"
    for K and w :: "nat \<Rightarrow> real^'m^'k \<Rightarrow> real^'n \<Rightarrow> real"
  proof -
    let ?idx = "to_nat_on (UNIV :: 'k set)"
    have idx: "bij_betw ?idx UNIV {..<CARD('k)}"
      by (rule to_nat_on_finite) simp
    define h where "h = the_inv_into (UNIV :: 'k set) ?idx"
    have idx_h: "?idx (h p) = p" if "p < CARD('k)" for p
      unfolding h_def using that idx
      by (intro f_the_inv_into_f) (auto simp: bij_betw_def)
    define e where "e p x = (axis (h p) x :: real^'m^'k)" for p and x :: "real^'m"
    have zero: "f i 0 c = 0" if "i < s" for i c
      by (rule bilinear_lzero[OF f[OF that]])
    define G where "G p x b = (\<Sum>i<s. (f i x (twist T (real (p * N)) b))\<^sup>2)" for p x b
    have one: "copies_form f s T N (e p x) b = G p x b" if p: "p < CARD('k)" for p x b
    proof -
      have "copies_form f s T N (e p x) b = (\<Sum>q\<in>UNIV. if q = h p then G p x b else 0)"
        unfolding copies_form_def
        by (intro sum.cong refl) (auto simp: e_def axis_def G_def idx_h[OF p] zero)
      then show ?thesis
        by simp
    qed
    have two: "copies_form f s T N (e p x + e q z) b = G p x b + G q z b"
      if p: "p < CARD('k)" and q: "q < CARD('k)" and pq: "p \<noteq> q" for p q x z b
    proof -
      have "h p \<noteq> h q"
        using idx_h[OF p] idx_h[OF q] pq by metis
      then have "copies_form f s T N (e p x + e q z) b
          = (\<Sum>a\<in>UNIV. (if a = h p then G p x b else 0) + (if a = h q then G q z b else 0))"
        unfolding copies_form_def
        by (intro sum.cong refl) (auto simp: e_def axis_def G_def idx_h[OF p] idx_h[OF q] zero)
      then show ?thesis
        by (simp add: sum.distrib)
    qed
    have "CARD('k) * s \<le> K"
    proof (rule glue[where w = w and e = e])
      show "unique_gram K s f"
        by (rule gram)
      show "\<forall>t<K. bilinear (w t)"
        by (rule w)
      have "linear (e p)" for p
        unfolding e_def[abs_def] by (intro linearI) (auto simp: axis_def vec_eq_iff)
      then show "\<forall>p<CARD('k). linear (e p)"
        by blast
      show "\<forall>p<CARD('k). \<forall>x b. (\<Sum>t<K. (w t (e p x) b)\<^sup>2)
          = (\<Sum>i<s. (f i x (twist T (real (p * N)) b))\<^sup>2)"
        using sq one unfolding G_def by simp
      show "\<forall>p<CARD('k). \<forall>q<CARD('k). p \<noteq> q \<longrightarrow> (\<forall>x z b. (\<Sum>t<K. (w t (e p x + e q z) b)\<^sup>2)
          = (\<Sum>i<s. (f i x (twist T (real (p * N)) b))\<^sup>2)
            + (\<Sum>i<s. (f i z (twist T (real (q * N)) b))\<^sup>2))"
        using sq two unfolding G_def by simp
    qed
    then show ?thesis
      by (simp add: mult.commute)
  qed
  then show ?thesis
    using N by blast
qed

end
