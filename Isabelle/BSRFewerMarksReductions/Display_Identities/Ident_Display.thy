(*  Title:      Ident_Display.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A display on the reference table whose unions contain those of a certified identity can be written with
   one square fewer.
*)

section \<open>Displays whose unions contain those of an identity\<close>

theory Ident_Display
  imports Ident_Check
begin

paragraph \<open>Idea.\<close>

text \<open>The identities of \<open>Ident_Check\<close> are about the display with the unions of the identity only. A display
  with more unions is that display plus further squares, so it also has one square fewer than the number of
  its forms. Adding squares of bilinear forms to a shorter sum of squares of bilinear forms keeps it a sum of
  squares of bilinear forms.\<close>

paragraph \<open>Scope.\<close>

text \<open>A display here is the 16 squares of the marked cells of the reference table and one square
  \<open>(z\<^sub>a + z\<^sub>b)\<^sup>2\<close> for each pair \<open>(a, b)\<close> of a finite set of unions. The conclusion is that its form is a sum of
  squares of bilinear forms with \<open>15 + #unions\<close> squares. This is NOT yet \<open>z\<^sub>2M(6,6) \<le> 25\<close>: the displays of a
  whole problem are not enumerated here.\<close>

paragraph \<open>Open.\<close>

text \<open>For which sets of unions that contain no identity of the list does the display still shorten?\<close>

subsection \<open>The form of a display\<close>

definition ref_display ::
  "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> (nat \<times> nat) set \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "ref_display \<rho> \<kappa> U x y =
    (\<Sum>c\<in>set P_ref. (cellv \<rho> \<kappa> c x y)\<^sup>2) +
    (\<Sum>p\<in>U. (cellv \<rho> \<kappa> (fst p) x y + cellv \<rho> \<kappa> (snd p) x y)\<^sup>2)"

text \<open>The sum of the squares of the forms of a list of unions without repeats is the form of the display with
  that set of unions. Reason: the squares of the marked cells and of the unions are summed separately.\<close>

lemma forms_sum:
  assumes "distinct A"
  shows "sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A)) = ref_display \<rho> \<kappa> (set A) x y"
proof -
  have dP: "distinct P_ref"
    unfolding P_ref_def by simp
  have "sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A)) =
      sum_list (map (\<lambda>c. (cellv \<rho> \<kappa> c x y)\<^sup>2) P_ref) +
      sum_list (map (\<lambda>p. (cellv \<rho> \<kappa> (fst p) x y + cellv \<rho> \<kappa> (snd p) x y)\<^sup>2) A)"
    unfolding forms_def by (simp add: lfv_def o_def case_prod_beta)
  also have "\<dots> = ref_display \<rho> \<kappa> (set A) x y"
    unfolding ref_display_def
    using sum.distinct_set_conv_list[OF dP, of "\<lambda>c. (cellv \<rho> \<kappa> c x y)\<^sup>2"]
      sum.distinct_set_conv_list[OF assms, of "\<lambda>p. (cellv \<rho> \<kappa> (fst p) x y + cellv \<rho> \<kappa> (snd p) x y)\<^sup>2"]
    by simp
  finally show ?thesis .
qed

subsection \<open>Adding squares\<close>

text \<open>Adding squares of bilinear forms indexed by a finite set to a sum of \<open>r\<close> squares of bilinear forms gives a
  sum of \<open>r + card X\<close> squares of bilinear forms. Reason: number the new forms after the old ones, and
  fill the remaining places with zero forms.\<close>

lemma append_squares:
  fixes g :: "nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
    and h :: "'c \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real"
  assumes g: "\<And>t. bilinear (g t)" and X: "finite X" and h: "\<And>p. p \<in> X \<Longrightarrow> bilinear (h p)"
  shows "\<exists>g' :: nat \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real. (\<forall>t. bilinear (g' t)) \<and>
    (\<forall>x y. (\<Sum>t<r + card X. (g' t x y)\<^sup>2) = (\<Sum>t<r. (g t x y)\<^sup>2) + (\<Sum>p\<in>X. (h p x y)\<^sup>2))"
proof -
  obtain e where e: "bij_betw e {0..<card X} X"
    using ex_bij_betw_nat_finite[OF X] by blast
  define g' where "g' t = (if t < r then g t else if t < r + card X then h (e (t - r)) else (\<lambda>x y. 0))" for t
  have bil: "bilinear (g' t)" for t
  proof -
    consider (a) "t < r" | (b) "r \<le> t" "t < r + card X" | (c) "r + card X \<le> t"
      by linarith
    then show ?thesis
    proof cases
      case a
      then show ?thesis
        unfolding g'_def using g by simp
    next
      case b
      then have "e (t - r) \<in> X"
        using bij_betwE[OF e] by auto
      then show ?thesis
        unfolding g'_def using b h by simp
    next
      case c
      then show ?thesis
        unfolding g'_def using bilinear_zero by simp
    qed
  qed
  have split: "(\<Sum>t<r + m. F t) = (\<Sum>t<r. F t) + (\<Sum>i<m. F (r + i))" for F :: "nat \<Rightarrow> real" and m
    by (induction m) simp_all
  have "(\<Sum>t<r + card X. (g' t x y)\<^sup>2) = (\<Sum>t<r. (g t x y)\<^sup>2) + (\<Sum>p\<in>X. (h p x y)\<^sup>2)" for x y
  proof -
    have "(\<Sum>t<r + card X. (g' t x y)\<^sup>2) = (\<Sum>t<r. (g' t x y)\<^sup>2) + (\<Sum>i<card X. (g' (r + i) x y)\<^sup>2)"
      by (rule split)
    moreover have "(\<Sum>t<r. (g' t x y)\<^sup>2) = (\<Sum>t<r. (g t x y)\<^sup>2)"
      by (rule sum.cong) (simp_all add: g'_def)
    moreover have "(\<Sum>i<card X. (g' (r + i) x y)\<^sup>2) = (\<Sum>i\<in>{0..<card X}. (h (e i) x y)\<^sup>2)"
      by (rule sum.cong) (simp_all add: g'_def atLeast0LessThan)
    moreover have "(\<Sum>i\<in>{0..<card X}. (h (e i) x y)\<^sup>2) = (\<Sum>p\<in>X. (h p x y)\<^sup>2)"
      by (rule sum.reindex_bij_betw[OF e])
    ultimately show ?thesis
      by simp
  qed
  with bil show ?thesis
    by blast
qed

subsection \<open>The theorem\<close>

text \<open>A display whose set of unions contains the unions of an identity that passes the check is a sum of
  squares of bilinear forms with \<open>15 + #unions\<close> squares. Reason: the display is the display of the identity plus
  the squares of the other unions; the first is shortened by \<open>ident_shortens\<close> and the others are added.\<close>

theorem display_shortens:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes ok: "chk_ident (A, ce)" and sub: "set A \<subseteq> U" and fin: "finite U"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<15 + card U. (g t x y)\<^sup>2) = ref_display \<rho> \<kappa> U x y)"
proof -
  have dA: "distinct A" and A8: "length A \<le> 8"
    using ok unfolding chk_ident_def by simp_all
  obtain g0 where g0: "\<And>t. bilinear (g0 t)"
    and e0: "\<And>x y. (\<Sum>t<length (forms A) - 1. (g0 t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A))"
    using ident_shortens[OF ok, of \<rho> \<kappa>] by blast
  have lenF: "length (forms A) - 1 = 15 + card (set A)"
    using dA unfolding forms_def P_ref_def by (simp add: distinct_card)
  define X where "X = U - set A"
  have finX: "finite X"
    unfolding X_def using fin by simp
  have cX: "card X = card U - card (set A)"
    unfolding X_def by (rule card_Diff_subset[OF finite_set sub])
  have cle: "card (set A) \<le> card U"
    by (rule card_mono[OF fin sub])
  define h where "h p x y = cellv \<rho> \<kappa> (fst p) x y + cellv \<rho> \<kappa> (snd p) x y" for p x y
  have hb: "bilinear (h p)" for p
  proof -
    have "bilinear (\<lambda>x y. 1 * cellv \<rho> \<kappa> (fst p) x y + 1 * cellv \<rho> \<kappa> (snd p) x y)"
      by (rule bilinear_comb[OF bilinear_cellv bilinear_cellv])
    then show ?thesis
      unfolding h_def by simp
  qed
  obtain g' where g': "\<And>t. bilinear (g' t)"
    and e1: "\<And>x y. (\<Sum>t<(15 + card (set A)) + card X. (g' t x y)\<^sup>2) =
      (\<Sum>t<15 + card (set A). (g0 t x y)\<^sup>2) + (\<Sum>p\<in>X. (h p x y)\<^sup>2)"
    using append_squares[where g = g0 and h = h and X = X and r = "15 + card (set A)", OF g0 finX hb] by auto
  have idx: "(15 + card (set A)) + card X = 15 + card U"
    using cX cle by simp
  have "(\<Sum>t<15 + card U. (g' t x y)\<^sup>2) = ref_display \<rho> \<kappa> U x y" for x y
  proof -
    have "(\<Sum>t<15 + card U. (g' t x y)\<^sup>2) = ref_display \<rho> \<kappa> (set A) x y + (\<Sum>p\<in>X. (h p x y)\<^sup>2)"
      using e1[of x y] idx e0[of x y] lenF forms_sum[OF dA, of \<rho> \<kappa> x y] by simp
    also have "\<dots> = ref_display \<rho> \<kappa> U x y"
    proof -
      have "(\<Sum>p\<in>U. (h p x y)\<^sup>2) = (\<Sum>p\<in>X. (h p x y)\<^sup>2) + (\<Sum>p\<in>set A. (h p x y)\<^sup>2)"
        unfolding X_def by (rule sum.subset_diff[OF sub fin])
      then show ?thesis
        unfolding ref_display_def h_def by simp
    qed
    finally show ?thesis .
  qed
  with g' show ?thesis
    by blast
qed

end
