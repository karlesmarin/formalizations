(*  Title:      Z2M64_Combinatorics.thy
    Author:     Carles Marin
*)

theory Z2M64_Combinatorics
  imports Complex_Main
begin

text \<open>The combinatorial core of "z_2M(6,4) = 16 is a corollary of z_2M(5,4) = 13": a C4-free set of
12 cells in a 6 x 4 grid has exactly two cells in each row, and five 2-edges leave some row touching
at most one of them.\<close>

section \<open>Definitions\<close>

definition cells :: "nat \<Rightarrow> (nat \<times> nat) set" where
  "cells m = {..<m} \<times> {..<4}"

text \<open>No two distinct rows share two distinct columns.\<close>

definition c4free :: "(nat \<times> nat) set \<Rightarrow> bool" where
  "c4free E \<longleftrightarrow> (\<forall>i i' j j'. i \<noteq> i' \<longrightarrow> j \<noteq> j' \<longrightarrow> (i, j) \<in> E \<longrightarrow> (i, j') \<in> E
     \<longrightarrow> (i', j) \<in> E \<longrightarrow> (i', j') \<in> E \<longrightarrow> False)"

definition row :: "(nat \<times> nat) set \<Rightarrow> nat \<Rightarrow> nat set" where
  "row E i = {j. (i, j) \<in> E}"

definition touch :: "(nat \<times> nat) set set \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set set" where
  "touch E2 i = {e \<in> E2. i \<in> fst ` e}"

section \<open>A binomial inequality\<close>

lemma choose_two_Suc: "Suc n choose 2 = n + (n choose 2)"
  using binomial_Suc_Suc[of n 1] by (simp only: Suc_1 choose_one)

lemma le_choose_two: "n \<le> (n choose 2) + 1"
  by (cases n) (simp_all add: choose_two_Suc)

lemma lt_choose_two: "n \<le> n choose 2" if "3 \<le> n" for n
proof -
  have "n \<noteq> 0" using that by simp
  then obtain k where k: "n = Suc k" by (cases n) auto
  have k2: "2 \<le> k" using that k by simp
  have "0 < k choose 2" using k2 by (simp add: zero_less_binomial_iff)
  then show ?thesis unfolding k choose_two_Suc by linarith
qed

section \<open>Rows of a C4-free set\<close>

lemma finite_row:
  assumes "E \<subseteq> cells m"
  shows "finite (row E i)"
proof (rule finite_subset[of _ "{..<4}"])
  show "row E i \<subseteq> {..<4}" using assms unfolding row_def cells_def by auto
qed simp

lemma card_E_rows:
  assumes "E \<subseteq> cells m"
  shows "card E = (\<Sum>i<m. card (row E i))"
proof -
  have "E = Sigma {..<m} (row E)" using assms unfolding row_def cells_def by auto
  then have "card E = card (Sigma {..<m} (row E))" by simp
  also have "\<dots> = (\<Sum>i<m. card (row E i))"
    by (rule card_SigmaI) (use finite_row[OF assms] in simp_all)
  finally show ?thesis .
qed

lemma sum_pairs_le:
  assumes sub: "E \<subseteq> cells m" and c4: "c4free E"
  shows "(\<Sum>i<m. card (row E i) choose 2) \<le> 6"
proof -
  define P where "P i = {p. p \<subseteq> row E i \<and> card p = 2}" for i
  have fin: "finite (row E i)" for i using finite_row[OF sub] .
  have cP: "card (P i) = card (row E i) choose 2" for i
    unfolding P_def using n_subsets[OF fin] by simp
  have finP: "finite (P i)" for i
    unfolding P_def using fin by (simp add: finite_subset)
  define S where "S = Sigma {..<m} P"
  have cS: "card S = (\<Sum>i<m. card (row E i) choose 2)"
    unfolding S_def using card_SigmaI[of "{..<m}" P] finP cP by simp
  have inj: "inj_on snd S"
  proof (rule inj_onI)
    fix u v assume u: "u \<in> S" and v: "v \<in> S" and e: "snd u = snd v"
    obtain i p where up: "u = (i, p)" by (cases u)
    obtain i' p' where vp: "v = (i', p')" by (cases v)
    have p: "p = p'" using e up vp by simp
    have pi: "p \<subseteq> row E i" "card p = 2" using u up unfolding S_def P_def by auto
    have pi': "p \<subseteq> row E i'" using v vp p unfolding S_def P_def by auto
    obtain j j' where jj: "p = {j, j'}" "j \<noteq> j'" using pi(2) by (auto simp: card_2_iff)
    have "i = i'"
    proof (rule ccontr)
      assume ne: "i \<noteq> i'"
      have "(i, j) \<in> E" "(i, j') \<in> E" "(i', j) \<in> E" "(i', j') \<in> E"
        using pi(1) pi' jj(1) unfolding row_def by auto
      then show False using c4 ne jj(2) unfolding c4free_def by blast
    qed
    then show "u = v" using up vp p by simp
  qed
  have "snd ` S \<subseteq> {p. p \<subseteq> {..<4} \<and> card p = 2}"
  proof
    fix q assume "q \<in> snd ` S"
    then obtain i where i: "(i, q) \<in> S" by auto
    have "q \<subseteq> row E i" "card q = 2" using i unfolding S_def P_def by auto
    moreover have "row E i \<subseteq> {..<4}" using sub unfolding row_def cells_def by auto
    ultimately show "q \<in> {p. p \<subseteq> {..<4} \<and> card p = 2}" by auto
  qed
  moreover have fB: "finite {p. p \<subseteq> {..<4::nat} \<and> card p = 2}"
    by (rule finite_subset[of _ "Pow {..<4}"]) auto
  ultimately have "card (snd ` S) \<le> card {p. p \<subseteq> {..<4::nat} \<and> card p = 2}"
    by (intro card_mono[OF fB])
  also have "\<dots> = 4 choose 2" using n_subsets[of "{..<4::nat}" 2] by simp
  also have "\<dots> = 6" by (simp add: eval_nat_numeral binomial_Suc_Suc)
  finally have "card (snd ` S) \<le> 6" .
  then show ?thesis using card_image[OF inj] cS by simp
qed

theorem rows_exactly_two:
  assumes sub: "E \<subseteq> cells 6" and c4: "c4free E" and card: "card E = 12" and i: "i < 6"
  shows "card (row E i) = 2"
proof -
  define r where "r j = card (row E j)" for j
  have sumr: "(\<Sum>j<6. r j) = 12" using card_E_rows[OF sub] card unfolding r_def by simp
  have sumc: "(\<Sum>j<6. r j choose 2) \<le> 6" using sum_pairs_le[OF sub c4] unfolding r_def .
  define t where "t j = int (r j choose 2) + 1 - int (r j)" for j
  have t0: "0 \<le> t j" for j unfolding t_def using le_choose_two[of "r j"] by simp
  have "(\<Sum>j<6. t j) = int (\<Sum>j<6. r j choose 2) + 6 - int (\<Sum>j<6. r j)"
    unfolding t_def by (simp add: sum_subtractf sum.distrib)
  also have "\<dots> \<le> 0"
  proof -
    have sc: "int (\<Sum>j<6. r j choose 2) \<le> int 6" by (subst zle_int) (rule sumc)
    have sr: "int (\<Sum>j<6. r j) = int 12" by (simp only: sumr)
    show ?thesis using sc sr by linarith
  qed
  finally have "(\<Sum>j<6. t j) \<le> 0" .
  moreover have "0 \<le> (\<Sum>j<6. t j)" by (rule sum_nonneg) (use t0 in simp)
  ultimately have "(\<Sum>j<6. t j) = 0" by simp
  then have tz: "\<forall>j\<in>{..<6}. t j = 0"
    using sum_nonneg_eq_0_iff[of "{..<6}" t] t0 by simp
  have le2: "r j \<le> 2" if "j < 6" for j
  proof (rule ccontr)
    assume "\<not> r j \<le> 2"
    then have "r j \<le> r j choose 2" using lt_choose_two by simp
    then have "0 < t j" unfolding t_def by simp
    with tz that show False by simp
  qed
  define u where "u j = 2 - int (r j)" for j
  have u0: "0 \<le> u j" if "j < 6" for j unfolding u_def using le2[OF that] by simp
  have "(\<Sum>j<6. u j) = 12 - int (\<Sum>j<6. r j)" unfolding u_def by (simp add: sum_subtractf)
  also have "\<dots> = 0" using sumr by simp
  finally have "(\<Sum>j<6. u j) = 0" .
  then have "\<forall>j\<in>{..<6}. u j = 0"
    using sum_nonneg_eq_0_iff[of "{..<6}" u] u0 by simp
  then show ?thesis using i unfolding u_def r_def by simp
qed

section \<open>Five 2-edges leave a row touching at most one\<close>

lemma card_filter_sum:
  assumes "finite A"
  shows "card {x \<in> A. P x} = (\<Sum>x\<in>A. if P x then 1 else 0)"
proof -
  have "card {x \<in> A. P x} = card (A \<inter> {x. P x})" by (simp add: Collect_conj_eq inf_commute)
  also have "\<dots> = (\<Sum>x\<in>A \<inter> {x. P x}. 1)" by (rule card_eq_sum)
  also have "\<dots> = (\<Sum>x\<in>A. if x \<in> {x. P x} then 1 else 0)" by (rule sum.inter_restrict[OF assms])
  finally show ?thesis by simp
qed

lemma sum_touch_le:
  assumes fin: "finite E2" and two: "\<And>e. e \<in> E2 \<Longrightarrow> card e = 2"
  shows "(\<Sum>i<m. card (touch E2 i)) \<le> 2 * card E2"
proof -
  have "(\<Sum>i<m. card (touch E2 i)) = (\<Sum>i<m. \<Sum>e\<in>E2. if i \<in> fst ` e then 1 else 0)"
    unfolding touch_def by (intro sum.cong refl card_filter_sum fin)
  also have "\<dots> = (\<Sum>e\<in>E2. \<Sum>i<m. if i \<in> fst ` e then 1 else 0)" by (rule sum.swap)
  also have "\<dots> \<le> (\<Sum>e\<in>E2. (2::nat))"
  proof (rule sum_mono)
    fix e assume e: "e \<in> E2"
    have fe: "finite e" using two[OF e] by (simp add: card_ge_0_finite)
    have "(\<Sum>i<m. if i \<in> fst ` e then 1 else 0) = card {i \<in> {..<m}. i \<in> fst ` e}"
      by (rule card_filter_sum[symmetric]) simp
    also have "\<dots> \<le> card (fst ` e)" using fe by (intro card_mono) auto
    also have "\<dots> \<le> card e" by (rule card_image_le[OF fe])
    also have "\<dots> = 2" by (rule two[OF e])
    finally show "(\<Sum>i<m. if i \<in> fst ` e then 1 else 0) \<le> (2::nat)" .
  qed
  also have "\<dots> = 2 * card E2" by simp
  finally show ?thesis .
qed

theorem some_row_touches_at_most_one:
  assumes two: "\<And>e. e \<in> E2 \<Longrightarrow> card e = 2" and card: "card E2 = 5"
  shows "\<exists>i<6. card (touch E2 i) \<le> 1"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have "\<And>i. i \<in> {..<6} \<Longrightarrow> 2 \<le> card (touch E2 i)" by auto
  then have "(\<Sum>i<(6::nat). (2::nat)) \<le> (\<Sum>i<(6::nat). card (touch E2 i))" by (intro sum_mono) simp
  then have "12 \<le> (\<Sum>i<(6::nat). card (touch E2 i))" by simp
  moreover have fin: "finite E2" using card by (simp add: card_ge_0_finite)
  ultimately show False using sum_touch_le[OF fin two, of 6] card by simp
qed

end
