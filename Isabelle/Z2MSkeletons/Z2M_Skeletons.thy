(*  Title:      Z2M_Skeletons.thy
    Author:     Carles Marin
*)

theory Z2M_Skeletons
  imports Z2M64_Combinatorics
begin

text \<open>Lemma 6 of the z_2M(m,4) note (skeletons): for m >= 6, z(m,4) = m + 6 and every C4-free set of
m + 6 cells has six rows with two cells (using the six pairs of columns once each) and m - 6 rows with
one cell. Also z(5,4) = 10 and the row profile of the C4-free sets of 10 cells in 5 x 4.
Definitions (cells, c4free, row) are those of Z2M64_Combinatorics.\<close>

section \<open>The row defect\<close>

definition tdef :: "nat \<Rightarrow> int" where
  "tdef r = int (r choose 2) + 1 - int r"

lemma tdef_nonneg: "0 \<le> tdef r"
  unfolding tdef_def using le_choose_two[of r] by simp

lemma tdef_zero_iff: "tdef r = 0 \<longleftrightarrow> r = 1 \<or> r = 2"
proof
  assume h: "tdef r = 0"
  show "r = 1 \<or> r = 2"
  proof (rule ccontr)
    assume "\<not> (r = 1 \<or> r = 2)"
    then have "r = 0 \<or> 3 \<le> r" by auto
    then show False
    proof
      assume "r = 0" then show False using h unfolding tdef_def by simp
    next
      assume "3 \<le> r"
      then have "r \<le> r choose 2" by (rule lt_choose_two)
      then show False using h unfolding tdef_def by simp
    qed
  qed
next
  assume "r = 1 \<or> r = 2"
  then show "tdef r = 0" unfolding tdef_def by (auto simp: eval_nat_numeral)
qed

lemma choose_two_01: "r \<le> 1 \<Longrightarrow> r choose 2 = 0"
  by (cases r) simp_all

lemma choose_two_eq2: "r = 2 \<Longrightarrow> r choose 2 = 1"
  by (simp add: eval_nat_numeral)

lemma sum_tdef:
  assumes sub: "E \<subseteq> cells m" and c4: "c4free E"
  shows "(\<Sum>i<m. tdef (card (row E i))) \<le> 6 + int m - int (card E)"
proof -
  have "(\<Sum>i<m. tdef (card (row E i)))
      = int (\<Sum>i<m. card (row E i) choose 2) + int m - int (\<Sum>i<m. card (row E i))"
    unfolding tdef_def by (simp add: sum_subtractf sum.distrib)
  also have "int (\<Sum>i<m. card (row E i)) = int (card E)" using card_E_rows[OF sub] by simp
  also have "int (\<Sum>i<m. card (row E i) choose 2) \<le> 6"
    using sum_pairs_le[OF sub c4] by linarith
  finally show ?thesis by linarith
qed

section \<open>(a) The upper bound m + 6\<close>

theorem skel_upper:
  assumes sub: "E \<subseteq> cells m" and c4: "c4free E"
  shows "card E \<le> m + 6"
proof -
  have "0 \<le> (\<Sum>i<m. tdef (card (row E i)))" by (rule sum_nonneg) (simp add: tdef_nonneg)
  then show ?thesis using sum_tdef[OF sub c4] by linarith
qed

section \<open>(c) Structure of the extremal sets\<close>

lemma row_inj_aux:
  assumes sub: "E \<subseteq> cells m" and c4: "c4free E" and ne: "i \<noteq> i'"
    and c2: "card (row E i) = 2" and eq: "row E i = row E i'"
  shows False
proof -
  obtain j j' where jj: "row E i = {j, j'}" "j \<noteq> j'" using c2 by (auto simp: card_2_iff)
  have "(i, j) \<in> E" "(i, j') \<in> E" using jj(1) unfolding row_def by auto
  moreover have "(i', j) \<in> E" "(i', j') \<in> E"
    using jj(1) eq unfolding row_def by auto
  ultimately show False using c4 ne jj(2) unfolding c4free_def by blast
qed

theorem skel_structure:
  assumes sub: "E \<subseteq> cells m" and c4: "c4free E" and card: "card E = m + 6"
  shows "\<And>i. i < m \<Longrightarrow> card (row E i) = 1 \<or> card (row E i) = 2"
    and "card {i \<in> {..<m}. card (row E i) = 2} = 6"
    and "card {i \<in> {..<m}. card (row E i) = 1} = m - 6"
    and "inj_on (row E) {i \<in> {..<m}. card (row E i) = 2}"
    and "row E ` {i \<in> {..<m}. card (row E i) = 2} = {p. p \<subseteq> {..<4} \<and> card p = 2}"
proof -
  define r where "r i = card (row E i)" for i
  have s0: "(\<Sum>i<m. tdef (r i)) = 0"
  proof -
    have "(\<Sum>i<m. tdef (r i)) \<le> 0" using sum_tdef[OF sub c4] card unfolding r_def by simp
    moreover have "0 \<le> (\<Sum>i<m. tdef (r i))" by (rule sum_nonneg) (simp add: tdef_nonneg)
    ultimately show ?thesis by simp
  qed
  have tz: "\<And>i. i < m \<Longrightarrow> tdef (r i) = 0"
    using s0 tdef_nonneg sum_nonneg_eq_0_iff[of "{..<m}" "\<lambda>i. tdef (r i)"] by simp
  have r12: "\<And>i. i < m \<Longrightarrow> r i = 1 \<or> r i = 2" using tz tdef_zero_iff by blast
  then show "\<And>i. i < m \<Longrightarrow> card (row E i) = 1 \<or> card (row E i) = 2" unfolding r_def .
  have sumC: "(\<Sum>i<m. r i choose 2) = 6"
  proof -
    have "(\<Sum>i<m. tdef (r i)) = int (\<Sum>i<m. r i choose 2) + int m - int (\<Sum>i<m. r i)"
      unfolding tdef_def by (simp add: sum_subtractf sum.distrib)
    moreover have "(\<Sum>i<m. r i) = m + 6" using card_E_rows[OF sub] card unfolding r_def by simp
    ultimately show ?thesis using s0 by linarith
  qed
  define T where "T = {i \<in> {..<m}. r i = 2}"
  define Ones where "Ones = {i \<in> {..<m}. r i = 1}"
  have fin: "finite {..<m}" by simp
  have c6: "card T = 6"
  proof -
    have "(\<Sum>i<m. r i choose 2) = (\<Sum>i<m. if r i = 2 then 1 else 0)"
    proof (rule sum.cong[OF refl])
      fix i assume "i \<in> {..<m}"
      then have "r i = 1 \<or> r i = 2" using r12 by simp
      then show "r i choose 2 = (if r i = 2 then 1 else 0)"
      proof
        assume h: "r i = 1"
        then have "r i choose 2 = 0" by (intro choose_two_01) simp
        then show ?thesis using h by simp
      next
        assume h: "r i = 2"
        then show ?thesis using choose_two_eq2 by simp
      qed
    qed
    also have "\<dots> = card T" unfolding T_def by (rule card_filter_sum[symmetric]) simp
    finally show ?thesis using sumC by simp
  qed
  show "card {i \<in> {..<m}. card (row E i) = 2} = 6" using c6 unfolding T_def r_def .
  have "{..<m} = T \<union> Ones" "T \<inter> Ones = {}"
    unfolding T_def Ones_def using r12 by auto
  then have "m = card T + card Ones"
    using card_Un_disjoint[of T Ones] fin by (metis T_def Ones_def card_lessThan finite_Un finite_subset
        inf_sup_ord(3) inf_sup_ord(4) fin)
  then show "card {i \<in> {..<m}. card (row E i) = 1} = m - 6" using c6 unfolding Ones_def r_def by simp
  have inj: "inj_on (row E) T"
    by (rule inj_onI) (use row_inj_aux[OF sub c4] in \<open>auto simp: T_def r_def\<close>)
  then show "inj_on (row E) {i \<in> {..<m}. card (row E i) = 2}" unfolding T_def r_def .
  have sub2: "row E ` T \<subseteq> {p. p \<subseteq> {..<4} \<and> card p = 2}"
  proof
    fix q assume "q \<in> row E ` T"
    then obtain i where "i \<in> T" "q = row E i" by auto
    then show "q \<in> {p. p \<subseteq> {..<4} \<and> card p = 2}"
      using sub unfolding T_def r_def row_def cells_def by auto
  qed
  have fB: "finite {p. p \<subseteq> {..<4::nat} \<and> card p = 2}"
    by (rule finite_subset[of _ "Pow {..<4}"]) auto
  have cB: "card {p. p \<subseteq> {..<4::nat} \<and> card p = 2} = 6"
    using n_subsets[of "{..<4::nat}" 2] by (simp add: eval_nat_numeral binomial_Suc_Suc)
  have "card (row E ` T) = 6" using card_image[OF inj] c6 by simp
  then have "row E ` T = {p. p \<subseteq> {..<4} \<and> card p = 2}"
    using card_subset_eq[OF fB sub2] cB by simp
  then show "row E ` {i \<in> {..<m}. card (row E i) = 2} = {p. p \<subseteq> {..<4} \<and> card p = 2}"
    unfolding T_def r_def .
qed

section \<open>(b) The extremal example\<close>

text \<open>Rows 0..5 carry the six pairs of columns, every later row carries column 0.\<close>

definition rs :: "nat \<Rightarrow> nat set" where
  "rs i = (if i = 0 then {0, 1} else if i = 1 then {0, 2} else if i = 2 then {0, 3}
           else if i = 3 then {1, 2} else if i = 4 then {1, 3} else if i = 5 then {2, 3} else {0})"

definition skel :: "nat \<Rightarrow> (nat \<times> nat) set" where
  "skel m = {(i, j). i < m \<and> j \<in> rs i}"

lemma rs_sub: "rs i \<subseteq> {..<4}" unfolding rs_def by auto

lemma skel_sub: "skel m \<subseteq> cells m" unfolding skel_def cells_def using rs_sub by auto

lemma row_skel: "i < m \<Longrightarrow> row (skel m) i = rs i" unfolding row_def skel_def by auto

lemma rs_pair_inj:
  assumes "i \<noteq> i'" "j \<noteq> j'" "j \<in> rs i" "j' \<in> rs i" "j \<in> rs i'" "j' \<in> rs i'"
  shows False
proof -
  have "i < 6 \<or> i \<ge> 6" "i' < 6 \<or> i' \<ge> 6" by auto
  then show False
  proof (elim disjE)
    assume "i < 6" "i' < 6"
    then show False using assms unfolding rs_def by (auto split: if_splits)
  next
    assume "i < 6" "6 \<le> i'"
    then show False using assms unfolding rs_def by (auto split: if_splits)
  next
    assume "6 \<le> i" "i' < 6"
    then show False using assms unfolding rs_def by (auto split: if_splits)
  next
    assume "6 \<le> i" "6 \<le> i'"
    then show False using assms unfolding rs_def by (auto split: if_splits)
  qed
qed

lemma c4free_skel: "c4free (skel m)"
  unfolding c4free_def skel_def using rs_pair_inj by blast

lemma card_rs: "card (rs i) = (if i < 6 then 2 else 1)"
  unfolding rs_def by (auto simp: eval_nat_numeral)

lemma card_skel_aux: "(\<Sum>i<n. card (rs i)) = (if n \<le> 6 then 2 * n else n + 6)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case using Suc card_rs[of n] by (auto simp: sum.lessThan_Suc)
qed

lemma card_skel: "card (skel m) = (if m \<le> 6 then 2 * m else m + 6)"
proof -
  have "card (skel m) = (\<Sum>i<m. card (row (skel m) i))" by (rule card_E_rows[OF skel_sub])
  also have "\<dots> = (\<Sum>i<m. card (rs i))" by (rule sum.cong) (simp_all add: row_skel)
  finally show ?thesis using card_skel_aux by simp
qed

section \<open>z(m,4)\<close>

definition zmax :: "nat \<Rightarrow> nat" where
  "zmax m = Max (card ` {E. E \<subseteq> cells m \<and> c4free E})"

lemma fin_family: "finite (card ` {E. E \<subseteq> cells m \<and> c4free E})"
proof -
  have "finite {E. E \<subseteq> cells m}" by (simp add: cells_def finite_Collect_subsets)
  then show ?thesis by (rule finite_imageI[OF finite_subset[rotated]]) auto
qed

theorem zmax_eq: assumes "6 \<le> m" shows "zmax m = m + 6"
  unfolding zmax_def
proof (rule Max_eqI[OF fin_family])
  fix x assume "x \<in> card ` {E. E \<subseteq> cells m \<and> c4free E}"
  then show "x \<le> m + 6" using skel_upper by auto
next
  show "m + 6 \<in> card ` {E. E \<subseteq> cells m \<and> c4free E}"
    using skel_sub c4free_skel card_skel assms by (auto intro!: image_eqI[of _ _ "skel m"])
qed

section \<open>The 5 x 4 case\<close>

text \<open>Row profile = the sorted list of the row sizes.\<close>

definition profile :: "(nat \<times> nat) set \<Rightarrow> nat list" where
  "profile E = sort (map (\<lambda>i. card (row E i)) [0..<5])"

lemma c2_1: "(1::nat) choose 2 = 0" and c2_2: "(2::nat) choose 2 = 1" and c2_3: "(3::nat) choose 2 = 3"
  and c2_4: "(4::nat) choose 2 = 6" and c2_0: "(0::nat) choose 2 = 0"
  by (simp_all add: eval_nat_numeral binomial_Suc_Suc)

lemma lin0: assumes "r \<le> (4::nat)"
  shows "int (r choose 2) \<ge> int r - 1 \<and> int (r choose 2) \<ge> 2 * int r - 3 \<and> int (r choose 2) \<ge> 4 * int r - 10"
proof -
  have "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3 \<or> r = 4" using assms by arith
  then show ?thesis by (elim disjE) (simp_all add: c2_0 c2_1 c2_2 c2_3 c2_4)
qed

lemma lin: assumes "r \<le> (4::nat)"
  shows "int (r choose 2) \<ge> int r - 1" and "int (r choose 2) \<ge> 2 * int r - 3"
    and "int (r choose 2) \<ge> 4 * int r - 10"
  using lin0[OF assms] by auto

lemma profile_arith1:
  assumes "a \<le> 4" "b \<le> 4" "c \<le> 4" "d \<le> 4" "e \<le> 4"
    and "(a choose 2) + (b choose 2) + (c choose 2) + (d choose 2) + (e choose 2) \<le> 6"
  shows "a + b + c + d + e \<le> 10"
proof -
  note la = lin[OF assms(1)] and lb = lin[OF assms(2)] and lc = lin[OF assms(3)]
    and ld = lin[OF assms(4)] and l5 = lin[OF assms(5)]
  show ?thesis using la lb lc ld l5 assms(6) by arith
qed

lemma profile_arith2:
  assumes "a \<le> 4" "b \<le> 4" "c \<le> 4" "d \<le> 4" "e \<le> 4"
    and "(a choose 2) + (b choose 2) + (c choose 2) + (d choose 2) + (e choose 2) \<le> 6"
    and s: "a + b + c + d + e = 10"
  shows "sort [a, b, c, d, e] = [2, 2, 2, 2, 2] \<or> sort [a, b, c, d, e] = [1, 2, 2, 2, 3]"
proof -
  note la = lin[OF assms(1)] and lb = lin[OF assms(2)] and lc = lin[OF assms(3)]
    and ld = lin[OF assms(4)] and l5 = lin[OF assms(5)]
  have a0: "a \<noteq> 0"
  proof
    assume h: "a = 0"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have a4: "a \<noteq> 4"
  proof
    assume h: "a = 4"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have b0: "b \<noteq> 0"
  proof
    assume h: "b = 0"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have b4: "b \<noteq> 4"
  proof
    assume h: "b = 4"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have c0: "c \<noteq> 0"
  proof
    assume h: "c = 0"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have c4: "c \<noteq> 4"
  proof
    assume h: "c = 4"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have d0: "d \<noteq> 0"
  proof
    assume h: "d = 0"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have d4: "d \<noteq> 4"
  proof
    assume h: "d = 4"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have e0: "e \<noteq> 0"
  proof
    assume h: "e = 0"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have e4: "e \<noteq> 4"
  proof
    assume h: "e = 4"
    show False using h la lb lc ld l5 assms(6) s by linarith
  qed
  have ha: "a = 1 \<or> a = 2 \<or> a = 3" using a0 a4 assms(1) by arith
  have hb: "b = 1 \<or> b = 2 \<or> b = 3" using b0 b4 assms(2) by arith
  have hc: "c = 1 \<or> c = 2 \<or> c = 3" using c0 c4 assms(3) by arith
  have hd: "d = 1 \<or> d = 2 \<or> d = 3" using d0 d4 assms(4) by arith
  have he: "e = 1 \<or> e = 2 \<or> e = 3" using e0 e4 assms(5) by arith
  from ha hb hc hd he assms(6) s show ?thesis
    by (elim disjE; clarsimp simp: c2_1 c2_2 c2_3)
qed

lemma sum5: "(\<Sum>i::nat<5. f i) = (f 0 + f 1 + f 2 + f 3 + f 4 :: nat)"
  by (simp add: numeral_eq_Suc sum.lessThan_Suc)

lemma row_le4: assumes "E \<subseteq> cells m" shows "card (row E i) \<le> 4"
proof -
  have "row E i \<subseteq> {..<4}" using assms unfolding row_def cells_def by auto
  then show ?thesis using card_mono[of "{..<4}" "row E i"] by simp
qed

lemma five_four_hyps:
  assumes sub: "E \<subseteq> cells 5" and c4: "c4free E"
  shows "(card (row E 0) choose 2) + (card (row E 1) choose 2) + (card (row E 2) choose 2)
      + (card (row E 3) choose 2) + (card (row E 4) choose 2) \<le> 6"
    and "card E = card (row E 0) + card (row E 1) + card (row E 2) + card (row E 3) + card (row E 4)"
  using sum_pairs_le[OF sub c4] card_E_rows[OF sub] by (simp_all add: sum5)

lemma five_four_upper:
  assumes sub: "E \<subseteq> cells 5" and c4: "c4free E"
  shows "card E \<le> 10"
  using profile_arith1[OF row_le4[OF sub] row_le4[OF sub] row_le4[OF sub] row_le4[OF sub]
      row_le4[OF sub] five_four_hyps(1)[OF sub c4]] five_four_hyps(2)[OF sub c4] by simp

lemma five_four_profile:
  assumes sub: "E \<subseteq> cells 5" and c4: "c4free E" and "card E = 10"
  shows "profile E = [2, 2, 2, 2, 2] \<or> profile E = [1, 2, 2, 2, 3]"
proof -
  have s: "card (row E 0) + card (row E 1) + card (row E 2) + card (row E 3) + card (row E 4) = 10"
    using five_four_hyps(2)[OF sub c4] assms(3) by simp
  show ?thesis
    using profile_arith2[OF row_le4[OF sub] row_le4[OF sub] row_le4[OF sub] row_le4[OF sub]
      row_le4[OF sub] five_four_hyps(1)[OF sub c4] s]
    unfolding profile_def by (simp add: numeral_eq_Suc)
qed

theorem z54: "zmax 5 = 10"
  unfolding zmax_def
proof (rule Max_eqI[OF fin_family])
  fix x assume "x \<in> card ` {E. E \<subseteq> cells 5 \<and> c4free E}"
  then show "x \<le> 10" using five_four_upper by auto
next
  show "10 \<in> card ` {E. E \<subseteq> cells 5 \<and> c4free E}"
    using skel_sub c4free_skel card_skel by (auto intro!: image_eqI[of _ _ "skel 5"])
qed

theorem profile_54:
  assumes "E \<subseteq> cells 5" "c4free E" "card E = 10"
  shows "profile E = [2, 2, 2, 2, 2] \<or> profile E = [1, 2, 2, 2, 3]"
  using five_four_profile[OF assms(1,2,3)] .

text \<open>Both profiles occur (so neither can be dropped): the first by skel 5, the second by an explicit set.\<close>

lemma profile_skel5: "profile (skel 5) = [2, 2, 2, 2, 2]"
  unfolding profile_def by (simp add: numeral_eq_Suc row_skel card_rs)

definition E32221 :: "(nat \<times> nat) set" where
  "E32221 = {(0,0),(0,1),(0,2),(1,0),(1,3),(2,1),(2,3),(3,2),(3,3),(4,0)}"

lemma E32221_sub: "E32221 \<subseteq> cells 5" unfolding E32221_def cells_def by auto

lemma E32221_c4: "c4free E32221"
  unfolding c4free_def E32221_def by auto

lemma E32221_card: "card E32221 = 10" unfolding E32221_def by simp

lemma profile_eq:
  "profile E = sort [card (row E 0), card (row E 1), card (row E 2), card (row E 3), card (row E 4)]"
  unfolding profile_def by (simp add: numeral_eq_Suc)

lemma E32221_profile: "profile E32221 = [1, 2, 2, 2, 3]"
proof -
  have r0: "row E32221 0 = {0,1,2}" and r1: "row E32221 1 = {0,3}" and r2: "row E32221 2 = {1,3}"
    and r3: "row E32221 3 = {2,3}" and r4: "row E32221 4 = {0}"
    unfolding row_def E32221_def by auto
  have c0: "card (row E32221 0) = 3" by (simp only: r0) simp
  have c1: "card (row E32221 1) = 2" by (simp only: r1) simp
  have c2: "card (row E32221 2) = 2" by (simp only: r2) simp
  have c3: "card (row E32221 3) = 2" by (simp only: r3) simp
  have c4: "card (row E32221 4) = 1" by (simp only: r4) simp
  show ?thesis by (simp only: profile_eq c0 c1 c2 c3 c4) simp
qed

section \<open>No oracles\<close>

text \<open>The build fails if any final theorem depends on an oracle (this includes skip_proof,
the oracle behind a skipped proof); \<open>Thm_Deps.all_oracles\<close> must be empty.\<close>

ML \<open>
  val oras = Thm_Deps.all_oracles
    [@{thm skel_upper}, @{thm skel_structure(1)}, @{thm skel_structure(2)}, @{thm skel_structure(3)},
     @{thm skel_structure(4)}, @{thm skel_structure(5)}, @{thm zmax_eq}, @{thm z54}, @{thm profile_54},
     @{thm E32221_profile}, @{thm profile_skel5}, @{thm E32221_c4}];
  val _ = if null oras then () else error ("oracles in final theorems: " ^ commas (map (fst o fst) oras));
\<close>

end
