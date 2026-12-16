(*  Title:      Cor_BT.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Corollary cor:bt of multiplicidad.tex: the Bollobas-Thomason bound floor((g+1)^2/4) on C(g) is attained
    exactly when g is not 3 mod 4, or g = 3; for g = 3 mod 4 with g >= 7 the excess is (g+1)/4, the parity
    term e_h * h/2 of Theorem thm:main.

    HYPOTHESIS: the closed forms of Theorem thm:main of the paper,
        C(2h) = h(h+1),   C(2h-1) = h^2 + e_h * h/2,   e_h = 1 if h even and h >= 4, else 0,
    are taken here as the DEFINITION of C.  Theorem thm:main itself (that these are the values of the
    combinatorial quantity C(g)) is NOT formalized here; this theory proves only the arithmetic corollary.

    Technical record, 16 Dec 2026. Finite checks revised with Codex (based on GPT-6, version
    and effort not exposed by the interface), Prometeox main thread. The two independent
    checks use kernel-checked simplification. The symbolic statements and proofs are unchanged.
*)

theory Cor_BT
  imports Main
begin

definition e_par :: "nat \<Rightarrow> nat" where
  "e_par h = (if even h \<and> h \<ge> 4 then 1 else 0)"

definition C :: "nat \<Rightarrow> nat" where
  "C g = (if even g
          then (let h = g div 2 in h * (h + 1))
          else (let h = (g + 1) div 2 in h * h + e_par h * (h div 2)))"

definition BT :: "nat \<Rightarrow> nat" where
  "BT g = (g + 1)\<^sup>2 div 4"

lemma BT_even: "g = 2 * k \<Longrightarrow> BT g = k * (k + 1)"
proof -
  assume g: "g = 2 * k"
  have "(g + 1)\<^sup>2 = 4 * (k * (k + 1)) + 1" by (simp add: g power2_eq_square algebra_simps)
  then show ?thesis unfolding BT_def by simp
qed

lemma BT_odd: "g = 2 * k + 1 \<Longrightarrow> BT g = (k + 1) * (k + 1)"
proof -
  assume g: "g = 2 * k + 1"
  have "(g + 1)\<^sup>2 = 4 * ((k + 1) * (k + 1))" by (simp add: g power2_eq_square algebra_simps)
  then show ?thesis unfolding BT_def by simp
qed

lemma C_even: "g = 2 * k \<Longrightarrow> C g = k * (k + 1)"
  unfolding C_def by simp

lemma C_odd: "g = 2 * k + 1 \<Longrightarrow> C g = (k + 1) * (k + 1) + e_par (k + 1) * ((k + 1) div 2)"
proof -
  assume g: "g = 2 * k + 1"
  show ?thesis unfolding C_def by (simp add: g)
qed

text \<open>Bollobas-Thomason lower bound, as a by-product.\<close>
theorem C_ge_BT: "BT g \<le> C g"
proof (cases "even g")
  case True
  then obtain k where "g = 2 * k" by (auto elim: evenE)
  then show ?thesis by (simp add: C_even BT_even)
next
  case False
  then obtain k where g: "g = 2 * k + 1" by (auto elim: oddE)
  have "C g = BT g + e_par (k + 1) * ((k + 1) div 2)" by (simp only: C_odd[OF g] BT_odd[OF g])
  then show ?thesis by simp
qed

theorem cor_bt_attained:
  assumes "g \<ge> 3"
  shows "C g = BT g \<longleftrightarrow> (g mod 4 \<noteq> 3 \<or> g = 3)"
proof (cases "even g")
  case True
  then obtain k where g: "g = 2 * k" by (auto elim: evenE)
  then have "g mod 4 \<noteq> 3" by presburger
  moreover have "C g = BT g" by (simp only: C_even[OF g] BT_even[OF g])
  ultimately show ?thesis by simp
next
  case False
  then obtain k where g: "g = 2 * k + 1" by (auto elim: oddE)
  have c: "C g = BT g + e_par (k + 1) * ((k + 1) div 2)" by (simp only: C_odd[OF g] BT_odd[OF g])
  have key: "C g = BT g \<longleftrightarrow> e_par (k + 1) * ((k + 1) div 2) = 0" using c by simp
  consider "odd k" "k \<ge> 3" | "odd k" "k < 3" | "even k" by (cases "even k"; cases "3 \<le> k") simp_all
  then show ?thesis
  proof cases
    case 1
    have "even (k + 1)" "k + 1 \<ge> 4" using 1 by auto
    then have e: "e_par (k + 1) = 1" unfolding e_par_def by simp
    have d: "(k + 1) div 2 \<noteq> 0" using 1 by simp
    have m3: "g mod 4 = 3" using 1(1) g by presburger
    have "g \<noteq> 3" using 1(2) g by simp
    then show ?thesis using key e d m3 by simp
  next
    case 2
    have "k \<noteq> 0" using assms g by auto
    with 2 have "k = 1" by presburger
    then have "g = 3" using g by simp
    moreover have "e_par (k + 1) = 0" using \<open>k = 1\<close> unfolding e_par_def by simp
    ultimately show ?thesis using key by simp
  next
    case 3
    then have "odd (k + 1)" by simp
    then have "e_par (k + 1) = 0" unfolding e_par_def by auto
    moreover have "g mod 4 \<noteq> 3" using 3 g by presburger
    ultimately show ?thesis using key by simp
  qed
qed

theorem cor_bt_excess:
  assumes "g mod 4 = 3" and "g \<ge> 7"
  shows "C g = BT g + (g + 1) div 4"
proof -
  from assms(1) have "odd g" by presburger
  then obtain k where g: "g = 2 * k + 1" by (auto elim: oddE)
  from assms(1) g have "odd k" by presburger
  with assms(2) g have "even (k + 1)" "k + 1 \<ge> 4" by auto
  then have e: "e_par (k + 1) = 1" unfolding e_par_def by simp
  have d: "(g + 1) div 4 = (k + 1) div 2" using g by presburger
  have "C g = BT g + e_par (k + 1) * ((k + 1) div 2)" by (simp only: C_odd[OF g] BT_odd[OF g])
  then show ?thesis using e d by simp
qed

text \<open>The excess is exactly the parity term e_h * h/2 of the closed form, with h = (g+1)/2.\<close>
theorem cor_bt_excess_is_parity_term:
  assumes "odd g"
  shows "C g = BT g + e_par ((g + 1) div 2) * (((g + 1) div 2) div 2)"
proof -
  from assms obtain k where g: "g = 2 * k + 1" by (auto elim: oddE)
  have h: "(g + 1) div 2 = k + 1" using g by simp
  show ?thesis unfolding h by (simp only: C_odd[OF g] BT_odd[OF g])
qed

text \<open>Sanity checks of the definition against the table of the paper (C(7) = 18, C(11) = 39) and a
  finite evaluation of the corollary, independent of the proofs above.\<close>
lemma cor_bt_examples: "C 3 = 4" "C 7 = 18" "C 11 = 39" "C 15 = 68" by code_simp+

lemma cor_bt_small: "\<forall>g \<in> {3..60}. (C g = BT g) = (g mod 4 \<noteq> 3 \<or> g = 3)"
proof -
  have split: "{i..60} = insert i {i+1..60}" if "i \<le> (60::nat)" for i
    using that by (auto; presburger)
  show ?thesis by (simp add: split C_def BT_def e_par_def Let_def power2_eq_square)
qed

thm_oracles C_ge_BT cor_bt_attained cor_bt_excess cor_bt_excess_is_parity_term
  cor_bt_examples cor_bt_small

end
