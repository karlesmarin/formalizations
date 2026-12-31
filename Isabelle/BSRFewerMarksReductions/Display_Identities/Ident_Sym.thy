(*  Title:      Ident_Sym.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Permuting rows and columns of the reference table does not change the length of a display.
*)

section \<open>Transport by a permutation of rows and columns\<close>

theory Ident_Sym
  imports Ident_Display
begin

paragraph \<open>Idea.\<close>

text \<open>A symmetry of the table sends the cell \<open>6i + j\<close> to \<open>6\<pi>(i) + \<tau>(j)\<close>. The value of a cell form after the
  symmetry is the value of the same cell with the row map composed with \<open>\<pi>\<close> and the column map with \<open>\<tau>\<close>. Since
  \<open>Ident_Display\<close> holds for every pair of maps, a display whose unions are the images of the unions of an identity
  is shortened too.\<close>

paragraph \<open>Scope.\<close>

text \<open>The permutations are of \<open>{0..<6}\<close> and the symmetry must send the marked cells onto the marked cells. The
  transposition of the table is not treated here: it exchanges the roles of \<open>x\<close> and \<open>y\<close>. This is NOT yet
  \<open>z\<^sub>2M(6,6) \<le> 25\<close>.\<close>

paragraph \<open>Open.\<close>

text \<open>Which of the 16 symmetries of the table are of this kind, and how many need the transposition?\<close>

definition sg :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "sg \<pi> \<tau> c = 6 * \<pi> (c div 6) + \<tau> (c mod 6)"

text \<open>The value of the image cell is the value of the cell with the composed maps. Reason: the image cell has
  row \<open>\<pi> i\<close> and column \<open>\<tau> j\<close> when both are below 6.\<close>

lemma cellv_sg:
  assumes "c < 36" and "\<And>i. i < 6 \<Longrightarrow> \<pi> i < 6" and "\<And>j. j < 6 \<Longrightarrow> \<tau> j < 6"
  shows "cellv \<rho> \<kappa> (sg \<pi> \<tau> c) x y = cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) c x y"
proof -
  have i: "c div 6 < 6" and j: "c mod 6 < 6"
    using assms(1) by simp_all
  have pi: "\<pi> (c div 6) < 6" and ta: "\<tau> (c mod 6) < 6"
    using assms(2,3) i j by simp_all
  have "(6 * \<pi> (c div 6) + \<tau> (c mod 6)) div 6 = \<pi> (c div 6)" "(6 * \<pi> (c div 6) + \<tau> (c mod 6)) mod 6 = \<tau> (c mod 6)"
    using ta by simp_all
  then show ?thesis
    unfolding cellv_def sg_def by simp
qed

text \<open>A display with the images of the unions is the display with the composed maps. Reason: the sum over the
  marked cells is reindexed by the symmetry, which permutes them, and the sum over the unions is reindexed
  by the images of the pairs, which are distinct.\<close>

lemma ref_display_sg:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes pi6: "\<And>i. i < 6 \<Longrightarrow> \<pi> i < 6" and ta6: "\<And>j. j < 6 \<Longrightarrow> \<tau> j < 6"
    and pinj: "inj_on \<pi> {0..<6}" and tainj: "inj_on \<tau> {0..<6}"
    and fixP: "sg \<pi> \<tau> ` set P_ref = set P_ref"
    and U: "\<And>a b. (a, b) \<in> U0 \<Longrightarrow> a < 36 \<and> b < 36"
  shows "ref_display \<rho> \<kappa> ((\<lambda>(a, b). (sg \<pi> \<tau> a, sg \<pi> \<tau> b)) ` U0) x y =
    ref_display (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) U0 x y"
proof -
  have inj_sg: "inj_on (sg \<pi> \<tau>) {0..<36}"
  proof (rule inj_onI)
    fix a b
    assume a: "a \<in> {0..<36}" and b: "b \<in> {0..<36}" and e: "sg \<pi> \<tau> a = sg \<pi> \<tau> b"
    have a6: "a div 6 < 6" "a mod 6 < 6" "b div 6 < 6" "b mod 6 < 6"
      using a b by simp_all
    have "(6 * \<pi> (a div 6) + \<tau> (a mod 6)) div 6 = \<pi> (a div 6)" "(6 * \<pi> (b div 6) + \<tau> (b mod 6)) div 6 = \<pi> (b div 6)"
      "(6 * \<pi> (a div 6) + \<tau> (a mod 6)) mod 6 = \<tau> (a mod 6)" "(6 * \<pi> (b div 6) + \<tau> (b mod 6)) mod 6 = \<tau> (b mod 6)"
      using pi6 ta6 a6 by simp_all
    then have "\<pi> (a div 6) = \<pi> (b div 6)" "\<tau> (a mod 6) = \<tau> (b mod 6)"
      using e unfolding sg_def by metis+
    then have "a div 6 = b div 6" "a mod 6 = b mod 6"
      using pinj tainj a6 unfolding inj_on_def by auto
    then show "a = b"
      by (metis div_mod_decomp)
  qed
  have cell: "cellv \<rho> \<kappa> (sg \<pi> \<tau> c) x y = cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) c x y" if c: "c < 36" for c
    by (rule cellv_sg[OF c]) (simp_all add: pi6 ta6)
  have P36: "\<And>c. c \<in> set P_ref \<Longrightarrow> c < 36"
    unfolding P_ref_def by auto
  have Psum: "(\<Sum>c\<in>set P_ref. (cellv \<rho> \<kappa> c x y)\<^sup>2) = (\<Sum>c\<in>set P_ref. (cellv \<rho> \<kappa> (sg \<pi> \<tau> c) x y)\<^sup>2)"
  proof -
    have "inj_on (sg \<pi> \<tau>) (set P_ref)"
      using inj_sg P36 by (auto intro: inj_on_subset)
    then have "(\<Sum>c\<in>sg \<pi> \<tau> ` set P_ref. (cellv \<rho> \<kappa> c x y)\<^sup>2) = (\<Sum>c\<in>set P_ref. (cellv \<rho> \<kappa> (sg \<pi> \<tau> c) x y)\<^sup>2)"
      by (simp add: sum.reindex)
    then show ?thesis
      using fixP by simp
  qed
  have injU: "inj_on (\<lambda>(a, b). (sg \<pi> \<tau> a, sg \<pi> \<tau> b)) U0"
  proof (rule inj_onI)
    fix p q
    assume p: "p \<in> U0" and q: "q \<in> U0" and e: "(case p of (a, b) \<Rightarrow> (sg \<pi> \<tau> a, sg \<pi> \<tau> b)) = (case q of (a, b) \<Rightarrow> (sg \<pi> \<tau> a, sg \<pi> \<tau> b))"
    obtain a b where pp: "p = (a, b)"
      by (cases p)
    obtain a' b' where qq: "q = (a', b')"
      by (cases q)
    have "a < 36" "b < 36" "a' < 36" "b' < 36"
      using U p q pp qq by simp_all
    then show "p = q"
      using e inj_sg unfolding pp qq inj_on_def by auto
  qed
  have Usum: "(\<Sum>p\<in>(\<lambda>(a, b). (sg \<pi> \<tau> a, sg \<pi> \<tau> b)) ` U0.
        (cellv \<rho> \<kappa> (fst p) x y + cellv \<rho> \<kappa> (snd p) x y)\<^sup>2) =
      (\<Sum>p\<in>U0. (cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) (fst p) x y + cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) (snd p) x y)\<^sup>2)"
  proof -
    define q where "q = (\<lambda>p. (cellv \<rho> \<kappa> (fst p) x y + cellv \<rho> \<kappa> (snd p) x y)\<^sup>2)"
    define h where "h = (\<lambda>(a, b). (sg \<pi> \<tau> a, sg \<pi> \<tau> b))"
    have "sum q (h ` U0) = sum (q \<circ> h) U0"
      by (rule sum.reindex) (use injU in \<open>simp add: h_def\<close>)
    also have "\<dots> = (\<Sum>p\<in>U0. (cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) (fst p) x y + cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) (snd p) x y)\<^sup>2)"
    proof (rule sum.cong[OF refl])
      fix p
      assume p: "p \<in> U0"
      obtain a b where pp: "p = (a, b)"
        by (cases p)
      have ab: "a < 36" "b < 36"
        using U p pp by simp_all
      have "(q \<circ> h) p = (cellv \<rho> \<kappa> (sg \<pi> \<tau> a) x y + cellv \<rho> \<kappa> (sg \<pi> \<tau> b) x y)\<^sup>2"
        by (simp add: q_def h_def pp)
      then show "(q \<circ> h) p = (cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) (fst p) x y + cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) (snd p) x y)\<^sup>2"
        by (simp only: cell[OF ab(1)] cell[OF ab(2)] pp fst_conv snd_conv)
    qed
    finally show ?thesis
      unfolding q_def h_def .
  qed
  have P2: "(\<Sum>c\<in>set P_ref. (cellv \<rho> \<kappa> (sg \<pi> \<tau> c) x y)\<^sup>2) = (\<Sum>c\<in>set P_ref. (cellv (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) c x y)\<^sup>2)"
    by (rule sum.cong[OF refl]) (simp only: cell[OF P36])
  show ?thesis
    unfolding ref_display_def using Psum P2 Usum by simp
qed

text \<open>A display whose unions are the images of a set that contains the unions of an identity is shortened.
  Reason: it is the display of the composed maps, to which \<open>display_shortens\<close> applies.\<close>

theorem display_shortens_sym:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes ok: "chk_ident (A, ce)" and sub: "set A \<subseteq> U0" and fin: "finite U0"
    and pi6: "\<And>i. i < 6 \<Longrightarrow> \<pi> i < 6" and ta6: "\<And>j. j < 6 \<Longrightarrow> \<tau> j < 6"
    and pinj: "inj_on \<pi> {0..<6}" and tainj: "inj_on \<tau> {0..<6}"
    and fixP: "sg \<pi> \<tau> ` set P_ref = set P_ref"
    and U: "\<And>a b. (a, b) \<in> U0 \<Longrightarrow> a < 36 \<and> b < 36"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<15 + card U0. (g t x y)\<^sup>2) =
      ref_display \<rho> \<kappa> ((\<lambda>(a, b). (sg \<pi> \<tau> a, sg \<pi> \<tau> b)) ` U0) x y)"
proof -
  obtain g where g: "\<And>t. bilinear (g t)"
    and e: "\<And>x y. (\<Sum>t<15 + card U0. (g t x y)\<^sup>2) = ref_display (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) U0 x y"
    using display_shortens[OF ok sub fin, of "\<rho> \<circ> \<pi>" "\<kappa> \<circ> \<tau>"] by blast
  have r: "\<And>x y. ref_display \<rho> \<kappa> ((\<lambda>(a, b). (sg \<pi> \<tau> a, sg \<pi> \<tau> b)) ` U0) x y =
      ref_display (\<rho> \<circ> \<pi>) (\<kappa> \<circ> \<tau>) U0 x y"
    using ref_display_sg[OF pi6 ta6 pinj tainj fixP U] by blast
  show ?thesis
    by (intro exI[of _ g] conjI allI g) (simp add: e r)
qed

end
