(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Expresses local and global maxima on a closed half-line.
   Includes the left endpoint when deciding whether there is a peak. *)
theory GHU_Peaks
  imports Complex_Main
begin

text \<open>Use a non-strict local maximum relative to a closed half-line. Thus the
  left endpoint counts. We will exclude even non-strict extra maxima.\<close>

definition peak :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "peak f l x \<longleftrightarrow> l \<le> x \<and> (\<exists>e>0. \<forall>y. l \<le> y \<longrightarrow> abs (y-x) < e \<longrightarrow> f y \<le> f x)"

definition summit :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "summit f l x \<longleftrightarrow> l \<le> x \<and> (\<forall>y. l \<le> y \<longrightarrow> y \<noteq> x \<longrightarrow> f y < f x)"

definition first_peak :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> bool" where
  "first_peak n x \<longleftrightarrow>
    (x = 1 \<and> n 1 \<le> 0) \<or> (0 < n 1 \<and> 1 < x \<and> n x = 0 \<and> (\<forall>y. 1 < y \<longrightarrow> y < x \<longrightarrow> 0 < n y))"

definition peak_set :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> bool" where
  "peak_set f l p double \<longleftrightarrow>
    (if double then \<exists>q>p. \<forall>x. peak f l x \<longleftrightarrow> x = p \<or> x = q
     else \<forall>x. peak f l x \<longleftrightarrow> x = p)"

lemma peak_neighbourhood:
  "peak f l x \<longleftrightarrow> l \<le> x \<and> (\<forall>\<^sub>F y in nhds x. l \<le> y \<longrightarrow> f y \<le> f x)"
  unfolding peak_def eventually_nhds_metric dist_real_def by blast

lemma summit_peak: "summit f l x \<Longrightarrow> peak f l x"
proof -
  assume s: "summit f l x"
  have "f y \<le> f x" if "l \<le> y" for y
    using s that unfolding summit_def by (cases "y = x") auto
  then show ?thesis using s unfolding peak_def summit_def by (intro conjI exI[of _ 1]; auto)
qed

lemma summit_unique:
  assumes "summit f l x" "summit f l y"
  shows "x = y"
  using assms unfolding summit_def by (metis less_asym)

lemma peak_excludes_rise:
  fixes f :: "real \<Rightarrow> real"
  assumes pk: "peak f l x" and xb: "x < b"
    and rises: "\<And>y. x < y \<Longrightarrow> y < b \<Longrightarrow> f x < f y"
  shows False
proof -
  obtain e where e: "0 < e" "\<And>y. l \<le> y \<Longrightarrow> abs (y-x) < e \<Longrightarrow> f y \<le> f x" and lx: "l \<le> x"
    using pk unfolding peak_def by blast
  let ?y = "(x + min b (x+e)) / 2"
  have xy: "x < ?y" using e(1) xb by (auto simp: min_def split: if_splits; linarith)
  have yb: "?y < b" using xb by (auto simp: min_def split: if_splits; linarith)
  have close: "?y-x < e" using min.cobounded2[of b "x+e"] e(1) by (simp add: field_simps; linarith)
  have near: "abs (?y-x) < e" using close xy by (subst abs_of_pos; linarith)
  have "f ?y \<le> f x" by (rule e(2)[OF _ near]) (use lx xy in linarith)
  with rises[OF xy yb] show False by simp
qed

lemma peak_excludes_fall:
  fixes f :: "real \<Rightarrow> real"
  assumes pk: "peak f l x" and la: "l \<le> a" and ax: "a < x"
    and falls: "\<And>y. a < y \<Longrightarrow> y < x \<Longrightarrow> f x < f y"
  shows False
proof -
  obtain e where e: "0 < e" "\<And>y. l \<le> y \<Longrightarrow> abs (y-x) < e \<Longrightarrow> f y \<le> f x"
    using pk unfolding peak_def by blast
  let ?y = "(x + max a (x-e)) / 2"
  have ay: "a < ?y" using ax by (auto simp: max_def split: if_splits; linarith)
  have yx: "?y < x" using e(1) ax by (auto simp: max_def split: if_splits; linarith)
  have key: "x-e \<le> max a (x-e)" by simp
  have close: "-e < ?y-x" using key e(1) by (simp add: field_simps; linarith)
  have near: "abs (?y-x) < e" using close yx by (subst abs_of_neg; linarith)
  have "f ?y \<le> f x" by (rule e(2)[OF _ near]) (use la ay in linarith)
  with falls[OF ay yx] show False by simp
qed

lemma peak_between:
  assumes h: "l \<le> a" "a < x" "x < b"
    and left: "\<And>y. a < y \<Longrightarrow> y < x \<Longrightarrow> f y < f x"
    and right: "\<And>y. x < y \<Longrightarrow> y < b \<Longrightarrow> f y < f x"
  shows "peak f l x"
proof -
  let ?e = "min (x-a) (b-x)"
  have "f y \<le> f x" if "l \<le> y" "abs (y-x) < ?e" for y
  proof (cases "y = x")
    case False
    have le: "y-x \<le> abs (y-x)" "-(y-x) \<le> abs (y-x)" by simp_all
    have low: "?e \<le> x-a" and high: "?e \<le> b-x" by simp_all
    have ay: "a < y" using le low that(2) by linarith
    have yb: "y < b" using le high that(2) by linarith
    then show ?thesis using ay False left[of y] right[of y] by linarith
  qed simp
  then show ?thesis unfolding peak_def using h by (intro conjI exI[of _ ?e]; auto; linarith)
qed

lemma peak_set_two_iff:
  assumes "peak_set f l p d"
  shows "(\<exists>x y. peak f l x \<and> peak f l y \<and> x \<noteq> y) \<longleftrightarrow> d"
proof (cases d)
  case True
  obtain q where q: "p < q" "\<forall>x. peak f l x \<longleftrightarrow> x = p \<or> x = q" using assms True unfolding peak_set_def by auto
  have "peak f l p \<and> peak f l q \<and> p \<noteq> q" using q by auto
  then show ?thesis using True by blast
next
  case False
  then show ?thesis using assms unfolding peak_set_def by auto
qed

lemma first_peak_iff:
  assumes "first_peak n p"
  shows "(p = 1 \<longleftrightarrow> n 1 \<le> 0) \<and> (0 < n 1 \<longrightarrow> 1 < p \<and> n p = 0 \<and> (\<forall>y. 1 < y \<longrightarrow> n y = 0 \<longrightarrow> p \<le> y))"
proof (cases "0 < n 1")
  case True
  have p: "1 < p" "n p = 0" "\<forall>y. 1 < y \<longrightarrow> y < p \<longrightarrow> 0 < n y"
    using assms True unfolding first_peak_def by auto
  have least: "p \<le> y" if "1 < y" "n y = 0" for y
    using p(3)[rule_format, OF that(1)] that(2) by linarith
  show ?thesis using True p least by auto
next
  case False
  then show ?thesis using assms unfolding first_peak_def by auto
qed

end
