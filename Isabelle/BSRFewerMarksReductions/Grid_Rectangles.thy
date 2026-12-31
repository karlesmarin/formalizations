(*  Title:      Grid_Rectangles.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Every set of 17 cells of a 6 x 6 grid contains the four corners of a rectangle, and some set
   of 16 cells contains none. This is the classical value z(6,6;2,2) = 16 of the Zarankiewicz
   problem.
*)

section \<open>Rectangles in the 6 by 6 grid\<close>

theory Grid_Rectangles
  imports "Segre_Persistence_SOS.Zarankiewicz_Cells"
begin

text \<open>Count the pairs of columns met by the rows. Each pair belongs to at most one row, and a row
  with \<open>d\<close> cells contains at least \<open>2 * d - 3\<close> pairs.\<close>

theorem c4_free_6_6_card_le:
  fixes E :: "(nat \<times> nat) set"
  assumes sub: "E \<subseteq> {0..<6} \<times> {0..<6}" and free: "c4_free E"
  shows "card E \<le> 16"
proof -
  have convex: "2 * d \<le> 3 + (d choose 2)" for d :: nat
  proof (induction d)
    case 0
    then show ?case
      by simp
  next
    case (Suc k)
    have step: "Suc k choose 2 = k + (k choose 2)"
      using binomial_Suc_Suc[where n = k and k = 1] by (simp add: numeral_2_eq_2)
    show ?case
    proof (cases "2 \<le> k")
      case True
      then show ?thesis
        unfolding step using Suc.IH by simp
    next
      case False
      then have "k = 0 \<or> k = 1"
        by linarith
      then show ?thesis
        by (auto simp: numeral_2_eq_2)
    qed
  qed
  have "2 * card E = (\<Sum>i\<in>{0..<6}. 2 * card (row_cells E i))"
    unfolding card_eq_sum_row_cells[OF sub] by (rule sum_distrib_left)
  also have "\<dots> \<le> (\<Sum>i\<in>{0..<6::nat}. 3 + (card (row_cells E i) choose 2))"
    by (rule sum_mono) (rule convex)
  also have "\<dots> = 18 + (\<Sum>i\<in>{0..<6}. card (row_cells E i) choose 2)"
    by (subst sum.distrib) simp
  also have "\<dots> \<le> 18 + (6 choose 2)"
    using sum_choose_two_le[OF sub free] by simp
  also have "\<dots> = 33"
    by (simp add: choose_two)
  finally show ?thesis
    by simp
qed

theorem rectangle_in_17_cells_of_6_6:
  fixes E :: "(nat \<times> nat) set"
  assumes "E \<subseteq> {0..<6} \<times> {0..<6}" and "17 \<le> card E"
  shows "\<exists>i i' j j'. i \<noteq> i' \<and> j \<noteq> j' \<and> (i, j) \<in> E \<and> (i, j') \<in> E \<and> (i', j) \<in> E \<and> (i', j') \<in> E"
proof -
  have "\<not> c4_free E"
    using c4_free_6_6_card_le[OF assms(1)] assms(2) by linarith
  then show ?thesis
    unfolding c4_free_def by blast
qed

theorem c4_free_6_6_card_16:
  "\<exists>E \<subseteq> {0..<6::nat} \<times> {0..<6::nat}. card E = 16 \<and> c4_free E"
proof -
  define E :: "(nat \<times> nat) set" where
    "E = set [(0, 1), (0, 2), (0, 4), (1, 0), (1, 2), (2, 0), (2, 3), (2, 4),
              (3, 0), (3, 1), (3, 5), (4, 1), (4, 3), (5, 2), (5, 3), (5, 5)]"
  have corners: "\<forall>p \<in> E. \<forall>q \<in> E. fst p \<noteq> fst q \<longrightarrow> snd p \<noteq> snd q \<longrightarrow>
      \<not> ((fst p, snd q) \<in> E \<and> (fst q, snd p) \<in> E)"
    unfolding E_def by code_simp
  have "c4_free E"
    unfolding c4_free_def
  proof (intro allI impI notI)
    fix i i' j j'
    assume ne: "i \<noteq> i'" "j \<noteq> j'"
      and mem: "(i, j) \<in> E \<and> (i, j') \<in> E \<and> (i', j) \<in> E \<and> (i', j') \<in> E"
    then have p: "(i, j) \<in> E" and q: "(i', j') \<in> E"
      by simp_all
    show False
      using bspec[OF bspec[OF corners p] q] ne mem by simp
  qed
  moreover have "card E = 16"
    unfolding E_def by code_simp
  moreover have "E \<subseteq> {0..<6} \<times> {0..<6}"
    unfolding E_def by simp
  ultimately show ?thesis
    by blast
qed

end
