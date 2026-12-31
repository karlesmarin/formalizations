(*  Title:      Marks_16.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Every rectangle-free set of 16 cells of the 6 by 6 grid is the image of one reference table under a
   permutation of the rows and a permutation of the columns.
*)

section \<open>The rectangle-free tables of 16 cells in the 6 by 6 grid\<close>

theory Marks_16
  imports Marks_16_Search "Segre_Persistence_SOS.Zarankiewicz_Cells"
begin

paragraph \<open>Idea.\<close>

text \<open>A set of cells is a family of six rows, each a set of columns. Two rows share at most one column, so
  \<open>\<Sum> C(d\<^sub>i,2) \<le> 15\<close>; with \<open>\<Sum> d\<^sub>i = 16\<close> the convexity of \<open>d \<mapsto> C(d,2) - 2d\<close> leaves slack 1. Hence every row
  has between one and four cells, at most one row is not of size 2 or 3, and the rows are all different. By hand,
  the degrees are \<open>(3,3,3,3,2,2)\<close>, \<open>(4,3,3,2,2,2)\<close> or \<open>(3,3,3,3,3,1)\<close>; in the second a triple meets the row of
  four in at most one column so it contains the two outside columns, and two such triples would share two; in
  the third, five triples that meet pairwise in at most one column put each column in at most two of them,
  and \<open>15 > 12\<close>; in the first, four triples meet pairwise in exactly one column, so the six columns are the
  edges of \<open>K\<^sub>4\<close> and the two pairs are two of the three pairs of opposite edges. Here the rows are moved so that
  the largest is \<open>{0..<k}\<close>, and the kernel runs through the remaining five rows (Marks_16_Search); that check
  replaces the hand argument for the shape and gives the permutations.\<close>

paragraph \<open>Scope.\<close>

text \<open>This classifies the tables of 16 cells without a rectangle in the 6 by 6 grid. It is NOT yet
  \<open>z\<^sub>2M(6,6) \<le> 25\<close>: it only fixes the table on which the reduction of the displays will be done. The value
  \<open>z(6,6;2,2) = 16\<close> is classical and is also in Grid_Rectangles.\<close>

paragraph \<open>Open.\<close>

text \<open>The same classification for the 6 by 6 tables of 15 cells, which are not all contained in one of 16.\<close>

subsection \<open>Rows as lists\<close>

text \<open>The reference table, row by row: 111000, 100110, 100001, 010101, 010010, 001011.\<close>

definition ref_table :: "(nat \<times> nat) set" where
  "ref_table = {(i, j). i < 6 \<and> j \<in> set (ref_lists ! i)}"

text \<open>Two rows without repeats share as many columns as the filter counts. Reason: the shared columns are the
  elements of the first row that pass the filter, and the filtered list has no repeats.\<close>

lemma cap_card:
  assumes "distinct ys"
  shows "card (set ys \<inter> set zs) = cap ys zs"
proof -
  have "set ys \<inter> set zs = set (filter (\<lambda>x. x \<in> set zs) ys)"
    by auto
  moreover have "card (set (filter (\<lambda>x. x \<in> set zs) ys)) = length (filter (\<lambda>x. x \<in> set zs) ys)"
    by (rule distinct_card[OF distinct_filter[OF assms]])
  ultimately show ?thesis
    unfolding cap_def by simp
qed

lemma cands_props:
  assumes "ys \<in> set cands"
  shows "distinct ys" and "1 \<le> length ys" and "length ys \<le> 4" and "set ys \<subseteq> {0..<6}"
proof -
  have sq: "ys \<in> set (subseqs [0..<6])" and len: "1 \<le> length ys \<and> length ys \<le> 4"
    using assms unfolding cands_def by auto
  show "distinct ys"
    by (rule subseqs_distinctD[OF sq distinct_upt])
  show "1 \<le> length ys" "length ys \<le> 4"
    using len by simp_all
  have "set ys \<in> Pow (set [0..<6])"
    using sq subseqs_powset[of "[0..<6]"] by blast
  then show "set ys \<subseteq> {0..<6}"
    by simp
qed

text \<open>Every set of one to four columns is one of the candidate rows. Reason: the subsequences of
  \<open>[0..<6]\<close> have exactly the sets of the power set, without repeats.\<close>

lemma cands_complete:
  assumes "A \<subseteq> {0..<6}" and "1 \<le> card A" and "card A \<le> 4"
  shows "\<exists>p<length cands. set (cands ! p) = A"
proof -
  have "A \<in> Pow (set [0..<6])"
    using assms(1) by simp
  then have "A \<in> set ` set (subseqs [0..<6])"
    using subseqs_powset[of "[0..<6]"] by blast
  then obtain ys where ys: "ys \<in> set (subseqs [0..<6])" "set ys = A"
    unfolding image_iff by blast
  have d: "distinct ys"
    by (rule subseqs_distinctD[OF ys(1) distinct_upt])
  have "length ys = card A"
    using ys(2) distinct_card[OF d] by simp
  then have "ys \<in> set cands"
    unfolding cands_def using ys(1) assms by auto
  then obtain p where "p < length cands" "cands ! p = ys"
    by (auto simp: in_set_conv_nth)
  then show ?thesis
    using ys(2) by blast
qed

lemma cands_inj:
  assumes "p < length cands" and "q < length cands" and "set (cands ! p) = set (cands ! q)"
  shows "p = q"
proof -
  have d1: "distinct (map set (subseqs [0..<6]))"
    by (rule distinct_set_subseqs[OF distinct_upt])
  then have inj: "inj_on set (set (subseqs [0..<6]))" and d2: "distinct (subseqs [0..<6])"
    by (simp_all add: distinct_map)
  have dc: "distinct cands"
    unfolding cands_def by (rule distinct_filter[OF d2])
  have sub: "set cands \<subseteq> set (subseqs [0..<6])"
    unfolding cands_def by auto
  have m1: "cands ! p \<in> set cands" and m2: "cands ! q \<in> set cands"
    using assms(1,2) by simp_all
  have "cands ! p = cands ! q"
    by (rule inj_onD[OF inj_on_subset[OF inj sub] assms(3) m1 m2])
  then show ?thesis
    using dc assms(1,2) by (simp add: nth_eq_iff_index_eq)
qed

subsection \<open>Moving a set of columns to an initial segment\<close>

text \<open>For every set of columns there is a permutation of the six columns taking it onto \<open>{0..<k}\<close>.
  Reason: biject the set and its complement with initial segments and put the second after the first.\<close>

lemma perm_to_initial:
  fixes A :: "nat set"
  assumes A: "A \<subseteq> {0..<6}"
  shows "\<exists>\<kappa>. bij_betw \<kappa> {0..<6} {0..<6} \<and> \<kappa> ` A = {0..<card A}"
proof -
  have finA: "finite A"
    by (rule finite_subset[OF A]) simp
  define B where "B = {0..<6} - A"
  have finB: "finite B"
    by (simp add: B_def)
  have cA: "card A \<le> 6"
    using card_mono[of "{0..<6}" A] A by simp
  have cAB: "card A + card B = 6"
    unfolding B_def using card_Diff_subset[OF finA A] cA by simp
  obtain f where f: "bij_betw f A {0..<card A}"
    using ex_bij_betw_finite_nat[OF finA] by blast
  obtain g where g: "bij_betw g B {0..<card B}"
    using ex_bij_betw_finite_nat[OF finB] by blast
  define \<kappa> where "\<kappa> x = (if x \<in> A then f x else card A + g x)" for x
  have kA: "bij_betw \<kappa> A {0..<card A}"
    by (rule bij_betw_cong[THEN iffD2, OF _ f]) (simp add: \<kappa>_def)
  have shift: "bij_betw (\<lambda>x. card A + g x) B {card A..<6}"
    unfolding bij_betw_def
  proof
    show "inj_on (\<lambda>x. card A + g x) B"
      using bij_betw_imp_inj_on[OF g] unfolding inj_on_def by simp
    show "(\<lambda>x. card A + g x) ` B = {card A..<6}"
    proof
      show "(\<lambda>x. card A + g x) ` B \<subseteq> {card A..<6}"
      proof
        fix y
        assume "y \<in> (\<lambda>x. card A + g x) ` B"
        then obtain x where x: "x \<in> B" "y = card A + g x"
          by blast
        have "g x \<in> g ` B"
          using x(1) by blast
        then have "g x < card B"
          using bij_betw_imp_surj_on[OF g] by simp
        then show "y \<in> {card A..<6}"
          using x(2) cAB by simp
      qed
      show "{card A..<6} \<subseteq> (\<lambda>x. card A + g x) ` B"
      proof
        fix y
        assume y: "y \<in> {card A..<6}"
        then have "y - card A \<in> {0..<card B}"
          using cAB by auto
        then have "y - card A \<in> g ` B"
          using bij_betw_imp_surj_on[OF g] by simp
        then obtain x where "x \<in> B" "g x = y - card A"
          by (auto simp: image_iff eq_commute)
        then show "y \<in> (\<lambda>x. card A + g x) ` B"
          using y by force
      qed
    qed
  qed
  have kB: "bij_betw \<kappa> B {card A..<6}"
    by (rule bij_betw_cong[THEN iffD2, OF _ shift]) (simp add: \<kappa>_def B_def)
  have "bij_betw \<kappa> (A \<union> B) ({0..<card A} \<union> {card A..<6})"
    by (rule bij_betw_combine[OF kA kB]) auto
  moreover have "A \<union> B = {0..<6}"
    using A by (auto simp: B_def)
  moreover have "{0..<card A} \<union> {card A..<6} = {0..<6}"
    using cA by auto
  ultimately have "bij_betw \<kappa> {0..<6} {0..<6}"
    by simp
  moreover have "\<kappa> ` A = {0..<card A}"
    by (rule bij_betw_imp_surj_on[OF kA])
  ultimately show ?thesis
    by blast
qed

subsection \<open>Degrees\<close>

text \<open>The slack of a row of \<open>d\<close> cells: \<open>2d \<le> 3 + C(d,2)\<close>, with equality exactly at 2 and 3.\<close>

lemma choose_two_succ: "Suc k choose 2 = k + (k choose 2)"
  using binomial_Suc_Suc[where n = k and k = 1] by (simp add: numeral_2_eq_2)

lemma slack_nonneg: "2 * d \<le> 3 + (d choose 2)"
proof (induction d)
  case 0
  then show ?case
    by simp
next
  case (Suc k)
  show ?case
  proof (cases "2 \<le> k")
    case True
    then show ?thesis
      unfolding choose_two_succ using Suc.IH by simp
  next
    case False
    then have "k = 0 \<or> k = 1"
      by linarith
    then show ?thesis
      by (auto simp: numeral_2_eq_2)
  qed
qed

lemma big_degree: "5 \<le> d \<Longrightarrow> 2 * d + 2 \<le> 3 + (d choose 2)"
proof (induction d rule: nat_induct_at_least)
  case base
  then show ?case
    by (simp add: choose_two)
next
  case (Suc n)
  then show ?case
    unfolding choose_two_succ by simp
qed

lemma degree_range:
  assumes "3 + (d choose 2) - 2 * d \<le> 1"
  shows "1 \<le> d \<and> d \<le> 4"
proof (cases "5 \<le> d")
  case True
  then show ?thesis
    using big_degree[OF True] assms by linarith
next
  case False
  then show ?thesis
    using assms by (cases d) (auto simp: numeral_2_eq_2)
qed

subsection \<open>Five rows after fixing the largest\<close>

lemma length5E:
  assumes "length l = 5"
  obtains a b c d e where "l = [a, b, c, d, e]"
proof -
  from assms obtain a l1 where 1: "l = a # l1" "length l1 = 4"
    by (cases l) auto
  from 1(2) obtain b l2 where 2: "l1 = b # l2" "length l2 = 3"
    by (cases l1) auto
  from 2(2) obtain c l3 where 3: "l2 = c # l3" "length l3 = 2"
    by (cases l2) auto
  from 3(2) obtain d l4 where 4: "l3 = d # l4" "length l4 = 1"
    by (cases l3) auto
  from 4(2) obtain e where "l4 = [e]"
    by (cases l4) auto
  with 1 2 3 4 that show thesis
    by simp
qed

text \<open>A family of six sets of columns, each of at most \<open>k\<close> cells, containing \<open>{0..<k}\<close>, with sizes adding up
  to 16 and any two sharing at most one column, has \<open>k = 3\<close> and is the image of the reference rows under a
  permutation of the columns. Reason: the five rows other than \<open>{0..<k}\<close> are listed in the order of the
  candidate rows and the check of Marks_16_Search is read at that choice.\<close>

lemma family_classification:
  fixes S :: "nat set set" and k :: nat
  assumes sub: "\<And>A. A \<in> S \<Longrightarrow> A \<subseteq> {0..<6} \<and> 1 \<le> card A \<and> card A \<le> k"
    and card6: "card S = 6" and k: "k = 3 \<or> k = 4" and Fin: "{0..<k} \<in> S"
    and pw: "\<And>A B. A \<in> S \<Longrightarrow> B \<in> S \<Longrightarrow> A \<noteq> B \<Longrightarrow> card (A \<inter> B) \<le> 1"
    and sum16: "(\<Sum>A\<in>S. card A) = 16"
  shows "k = 3 \<and> (\<exists>ks. length ks = 6 \<and> distinct ks \<and> (\<forall>x\<in>set ks. x < 6) \<and>
    (\<forall>r\<in>set ref_lists. (\<lambda>j. ks ! j) ` set r \<in> S))"
proof -
  have finS: "finite S"
    using card6 by (metis card.infinite zero_neq_numeral)
  define T where "T = S - {{0..<k}}"
  have ST: "S = insert {0..<k} T" and nT: "{0..<k} \<notin> T"
    unfolding T_def using Fin by auto
  have finT: "finite T"
    unfolding T_def using finS by simp
  have cardT: "card T = 5"
    unfolding T_def using card_Diff_singleton[OF Fin] card6 by simp
  have k4: "k \<le> 4"
    using k by auto
  have Tsub: "A \<in> T \<Longrightarrow> A \<subseteq> {0..<6} \<and> 1 \<le> card A \<and> card A \<le> 4" for A
    unfolding T_def using sub[of A] k4 by auto
  define P where "P = {p. p < length cands \<and> set (cands ! p) \<in> T}"
  have imgP: "(\<lambda>p. set (cands ! p)) ` P = T"
  proof
    show "(\<lambda>p. set (cands ! p)) ` P \<subseteq> T"
      by (auto simp: P_def)
    show "T \<subseteq> (\<lambda>p. set (cands ! p)) ` P"
    proof
      fix A
      assume A: "A \<in> T"
      from cands_complete[of A] Tsub[OF A] obtain p where "p < length cands" "set (cands ! p) = A"
        by blast
      then show "A \<in> (\<lambda>p. set (cands ! p)) ` P"
        using A unfolding P_def by blast
    qed
  qed
  have injP: "inj_on (\<lambda>p. set (cands ! p)) P"
    by (rule inj_onI) (auto simp: P_def dest: cands_inj)
  have cardP: "card P = 5"
    using card_image[OF injP] imgP cardT by simp
  have finP: "finite P"
    by (rule finite_subset[where B = "{..<length cands}"]) (auto simp: P_def)
  define l where "l = sorted_list_of_set P"
  have l_set: "set l = P"
    unfolding l_def using finP by simp
  have l_dist: "distinct l"
    unfolding l_def by simp
  have l_len: "length l = 5"
    using distinct_card[OF l_dist] l_set cardP by simp
  have l_sort: "sorted_wrt (<) l"
    unfolding strict_sorted_iff l_def using l_dist by (simp add: l_def)
  obtain a b c d e where l5: "l = [a, b, c, d, e]"
    using length5E[OF l_len] by blast
  have order: "a < b" "b < c" "c < d" "d < e"
    using l_sort l5 by simp_all
  have memP: "a \<in> P" "b \<in> P" "c \<in> P" "d \<in> P" "e \<in> P"
    using l_set l5 by auto
  have Pset: "P = {a, b, c, d, e}"
    using l_set l5 by auto
  have Plen: "p < length cands" if "p \<in> P" for p
    using that unfolding P_def by simp
  have PT: "set (cands ! p) \<in> T" if "p \<in> P" for p
    using that unfolding P_def by simp
  have PS: "set (cands ! p) \<in> S" if "p \<in> P" for p
    using PT[OF that] unfolding ST by auto
  have dP: "distinct (cands ! p)" if "p \<in> P" for p
    using cands_props(1)[OF nth_mem[OF Plen[OF that]]] by simp
  have lenP: "length (cands ! p) = card (set (cands ! p))" if "p \<in> P" for p
    using distinct_card[OF dP[OF that]] by simp
  have len_bounds: "1 \<le> length (cands ! p) \<and> length (cands ! p) \<le> k" if "p \<in> P" for p
    using sub[OF PS[OF that]] lenP[OF that] by simp
  have cap_le: "cap (cands ! p) (cands ! q) \<le> 1" if p: "p \<in> P" and q: "q \<in> P" and pq: "p \<noteq> q" for p q
  proof -
    have "set (cands ! p) \<noteq> set (cands ! q)"
      using cands_inj[OF Plen[OF p] Plen[OF q]] pq by blast
    then show ?thesis
      using pw[OF PS[OF p] PS[OF q]] cap_card[OF dP[OF p], of "cands ! q"] by simp
  qed
  have cap_F: "cap (cands ! p) [0..<k] \<le> 1" if p: "p \<in> P" for p
  proof -
    have "set (cands ! p) \<noteq> {0..<k}"
      using PT[OF p] nT by auto
    then show ?thesis
      using pw[OF PS[OF p] Fin] cap_card[OF dP[OF p], of "[0..<k]"] by simp
  qed
  have sumT: "(\<Sum>A\<in>T. card A) = (\<Sum>p\<in>P. length (cands ! p))"
  proof -
    have "(\<Sum>A\<in>T. card A) = (\<Sum>p\<in>P. card (set (cands ! p)))"
      using sum.reindex[OF injP, where g = card] imgP by (simp add: o_def)
    then show ?thesis
      using lenP by simp
  qed
  have sumS: "k + (\<Sum>p\<in>P. length (cands ! p)) = 16"
  proof -
    have "(\<Sum>A\<in>S. card A) = card {0..<k} + (\<Sum>A\<in>T. card A)"
      unfolding ST by (simp add: sum.insert[OF finT nT])
    then show ?thesis
      using sum16 sumT by simp
  qed
  have sum5: "k + (length (cands ! a) + length (cands ! b) + length (cands ! c) +
      length (cands ! d) + length (cands ! e)) = 16"
  proof -
    have "(\<Sum>p\<in>P. length (cands ! p)) = sum_list (map (\<lambda>p. length (cands ! p)) l)"
      using sum.distinct_set_conv_list[OF l_dist] l_set by simp
    then show ?thesis
      using sumS l5 by simp
  qed
  have ba: "1 \<le> length (cands ! a) \<and> length (cands ! a) \<le> k" "1 \<le> length (cands ! b) \<and> length (cands ! b) \<le> k"
    "1 \<le> length (cands ! c) \<and> length (cands ! c) \<le> k" "1 \<le> length (cands ! d) \<and> length (cands ! d) \<le> k"
    "1 \<le> length (cands ! e) \<and> length (cands ! e) \<le> k"
    using len_bounds[OF memP(1)] len_bounds[OF memP(2)] len_bounds[OF memP(3)] len_bounds[OF memP(4)]
      len_bounds[OF memP(5)] by blast+
  have chk: "chk cands k"
    using k chk_3 chk_4 by auto
  have ne: "a \<noteq> b" "a \<noteq> c" "a \<noteq> d" "a \<noteq> e" "b \<noteq> c" "b \<noteq> d" "b \<noteq> e" "c \<noteq> d" "c \<noteq> e" "d \<noteq> e"
    using order by simp_all
  have caps:
    "cap (cands ! b) (cands ! a) \<le> 1" "cap (cands ! c) (cands ! a) \<le> 1" "cap (cands ! c) (cands ! b) \<le> 1"
    "cap (cands ! d) (cands ! a) \<le> 1" "cap (cands ! d) (cands ! b) \<le> 1" "cap (cands ! d) (cands ! c) \<le> 1"
    "cap (cands ! e) (cands ! a) \<le> 1" "cap (cands ! e) (cands ! b) \<le> 1" "cap (cands ! e) (cands ! c) \<le> 1"
    "cap (cands ! e) (cands ! d) \<le> 1"
    using cap_le[OF memP(2) memP(1)] cap_le[OF memP(3) memP(1)] cap_le[OF memP(3) memP(2)]
      cap_le[OF memP(4) memP(1)] cap_le[OF memP(4) memP(2)] cap_le[OF memP(4) memP(3)]
      cap_le[OF memP(5) memP(1)] cap_le[OF memP(5) memP(2)] cap_le[OF memP(5) memP(3)]
      cap_le[OF memP(5) memP(4)] ne by simp_all
  have leafa: "leaf k [a, b, c, d, e] [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e]"
  proof (rule chk_elim[OF chk order(1) order(2) order(3) order(4)])
    show "e < length cands"
      by (rule Plen[OF memP(5)])
    show "stage k [0..<k] [] (cands ! a)"
      unfolding stage_iff using cap_F[OF memP(1)] ba sum5 by (simp; arith)
    show "stage k [0..<k] [cands ! a] (cands ! b)"
      unfolding stage_iff using cap_F[OF memP(2)] ba sum5 caps by (simp; arith)
    show "stage k [0..<k] [cands ! a, cands ! b] (cands ! c)"
      unfolding stage_iff using cap_F[OF memP(3)] ba sum5 caps by (simp; arith)
    show "stage k [0..<k] [cands ! a, cands ! b, cands ! c] (cands ! d)"
      unfolding stage_iff using cap_F[OF memP(4)] ba sum5 caps by (simp; arith)
    show "stage k [0..<k] [cands ! a, cands ! b, cands ! c, cands ! d] (cands ! e)"
      unfolding stage_iff using cap_F[OF memP(5)] ba sum5 caps by (simp; arith)
  qed
  have cond: "k + sum_list (map length [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e]) = 16"
    using sum5 by (simp; arith)
  have leaf2: "k = 3 \<and> list_ex (\<lambda>w. fst w = [a, b, c, d, e] \<and>
      good (snd w) [0..<3] [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e]) witnesses"
    using leafa cond unfolding leaf_def by simp
  have k3: "k = 3"
    using leaf2 by simp
  obtain w where w: "w \<in> set witnesses" "fst w = [a, b, c, d, e]"
    and gd: "good (snd w) [0..<3] [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e]"
    using leaf2 unfolding list_ex_iff by auto
  define ks where "ks = snd w"
  have rows_in: "X \<in> set ([0..<3] # [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e]) \<Longrightarrow> set X \<in> S" for X
  proof -
    assume "X \<in> set ([0..<3] # [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e])"
    then have "X = [0..<3] \<or> X = cands ! a \<or> X = cands ! b \<or> X = cands ! c \<or> X = cands ! d \<or> X = cands ! e"
      by auto
    then show "set X \<in> S"
      using Fin k3 PS memP by auto
  qed
  have "length ks = 6" "distinct ks" "\<forall>x\<in>set ks. x < 6"
    and img: "\<And>r. r \<in> set ref_lists \<Longrightarrow> \<exists>X\<in>set ([0..<3] # [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e]).
      (\<forall>x\<in>set (map (\<lambda>j. ks ! j) r). x \<in> set X) \<and> (\<forall>x\<in>set X. x \<in> set (map (\<lambda>j. ks ! j) r))"
    using gd unfolding good_def ks_def list_all_iff list_ex_iff Let_def by auto
  have "\<forall>r\<in>set ref_lists. (\<lambda>j. ks ! j) ` set r \<in> S"
  proof
    fix r
    assume r: "r \<in> set ref_lists"
    obtain X where X: "X \<in> set ([0..<3] # [cands ! a, cands ! b, cands ! c, cands ! d, cands ! e])"
      and 1: "\<forall>x\<in>set (map (\<lambda>j. ks ! j) r). x \<in> set X" and 2: "\<forall>x\<in>set X. x \<in> set (map (\<lambda>j. ks ! j) r)"
      using img[OF r] by blast
    have "set (map (\<lambda>j. ks ! j) r) = set X"
      using 1 2 by blast
    then show "(\<lambda>j. ks ! j) ` set r \<in> S"
      using rows_in[OF X] by simp
  qed
  then show ?thesis
    using k3 \<open>length ks = 6\<close> \<open>distinct ks\<close> \<open>\<forall>x\<in>set ks. x < 6\<close> by blast
qed

subsection \<open>Six rows\<close>

text \<open>The reference rows are all different. Reason: they share at most one column and each has two.\<close>

lemma ref_distinct:
  assumes "i < 6" and "j < 6" and "set (ref_lists ! i) = set (ref_lists ! j)"
  shows "i = j"
proof (rule ccontr)
  assume ne: "i \<noteq> j"
  have h: "\<forall>i\<in>{0..<6}. \<forall>j\<in>{0..<6}. i = j \<or> cap (ref_lists ! i) (ref_lists ! j) \<le> 1"
    using ref_lists_cap unfolding list_all_iff by simp
  have "cap (ref_lists ! i) (ref_lists ! j) \<le> 1"
    using h assms(1,2) ne by (metis atLeastLessThan_iff bot_nat_0.extremum)
  moreover have "cap (ref_lists ! i) (ref_lists ! j) = length (ref_lists ! i)"
    unfolding cap_def using assms(3) by (simp add: filter_True)
  moreover have "2 \<le> length (ref_lists ! i)"
    using ref_lists_length assms(1) unfolding list_all_iff by auto
  ultimately show False
    by simp
qed

text \<open>A list of six rows of at most four cells each, pairwise sharing at most one column and with 16 cells in
  all, is the reference table up to a permutation of rows and one of columns. Reason: the degrees of the six
  rows leave a slack of 1; the largest row is moved to \<open>{0..<k}\<close> and the five others are read by
  \<open>family_classification\<close>.\<close>

lemma rows_classification:
  fixes R :: "nat \<Rightarrow> nat set"
  assumes sub: "\<And>i. i < 6 \<Longrightarrow> R i \<subseteq> {0..<6}"
    and pw: "\<And>i j. i < 6 \<Longrightarrow> j < 6 \<Longrightarrow> i \<noteq> j \<Longrightarrow> card (R i \<inter> R j) \<le> 1"
    and sum16: "(\<Sum>i\<in>{0..<6}. card (R i)) = 16"
    and ch: "(\<Sum>i\<in>{0..<6}. card (R i) choose 2) \<le> 15"
  shows "\<exists>\<rho> \<kappa>. bij_betw \<rho> {0..<6} {0..<6} \<and> bij_betw \<kappa> {0..<6} {0..<6} \<and>
    (\<forall>i<6. R (\<rho> i) = \<kappa> ` set (ref_lists ! i))"
proof -
  define d where "d i = card (R i)" for i
  define x where "x i = 3 + (d i choose 2) - 2 * d i" for i
  have xeq: "x i + 2 * d i = 3 + (d i choose 2)" for i
    unfolding x_def using slack_nonneg[of "d i"] by simp
  have sx: "(\<Sum>i\<in>{0..<6}. x i) \<le> 1"
  proof -
    have "(\<Sum>i\<in>{0..<6}. x i) + 2 * (\<Sum>i\<in>{0..<6}. d i) = (\<Sum>i\<in>{0..<6}. (x i + 2 * d i))"
      by (simp add: sum.distrib sum_distrib_left)
    also have "\<dots> = (\<Sum>i\<in>{0..<6}. 3 + (d i choose 2))"
      using xeq by simp
    also have "\<dots> = 18 + (\<Sum>i\<in>{0..<6}. d i choose 2)"
      by (simp add: sum.distrib)
    finally show ?thesis
      using sum16 ch unfolding d_def by simp
  qed
  have x1: "x i \<le> 1" if "i < 6" for i
  proof -
    have "(\<Sum>k\<in>{i}. x k) \<le> (\<Sum>k\<in>{0..<6}. x k)"
      by (rule sum_mono2) (use that in auto)
    then show ?thesis
      using sx by simp
  qed
  have x2: "x i + x j \<le> 1" if "i < 6" "j < 6" "i \<noteq> j" for i j
  proof -
    have "(\<Sum>k\<in>{i, j}. x k) \<le> (\<Sum>k\<in>{0..<6}. x k)"
      by (rule sum_mono2) (use that in auto)
    then show ?thesis
      using sx that by simp
  qed
  have deg: "1 \<le> d i \<and> d i \<le> 4" if "i < 6" for i
    using degree_range[of "d i"] x1[OF that] unfolding x_def by simp
  have distinct_rows: "R i \<noteq> R j" if "i < 6" "j < 6" "i \<noteq> j" for i j
  proof
    assume eq: "R i = R j"
    have "card (R i) \<le> 1"
      using pw[OF that] eq by simp
    then have di: "d i = 1" and dj: "d j = 1"
      using deg[OF that(1)] deg[OF that(2)] eq unfolding d_def by auto
    have "x i = 1" "x j = 1"
      unfolding x_def di dj by (simp_all add: choose_two)
    then show False
      using x2[OF that] by simp
  qed
  obtain i0 where i0: "i0 \<in> {0..<6}" and max: "\<And>i. i \<in> {0..<6} \<Longrightarrow> d i \<le> d i0"
  proof -
    have "Max (d ` {0..<6}) \<in> d ` {0..<6}"
      by (rule Max_in) auto
    then obtain i0 where i0: "i0 \<in> {0..<6}" "d i0 = Max (d ` {0..<6})"
      by (auto simp: image_iff eq_commute)
    have "d i \<le> d i0" if "i \<in> {0..<6}" for i
      using Max_ge[of "d ` {0..<6}" "d i"] that i0 by auto
    with i0 that show thesis
      by blast
  qed
  define k where "k = d i0"
  have k34: "k = 3 \<or> k = 4"
  proof -
    have "k \<le> 4"
      unfolding k_def using deg i0 by auto
    moreover have "3 \<le> k"
    proof (rule ccontr)
      assume "\<not> 3 \<le> k"
      then have "\<And>i. i \<in> {0..<6} \<Longrightarrow> d i \<le> 2"
        using max unfolding k_def by fastforce
      then have "(\<Sum>i\<in>{0..<6}. d i) \<le> (\<Sum>i\<in>{0..<6::nat}. (2::nat))"
        by (intro sum_mono) auto
      then show False
        using sum16 unfolding d_def by simp
    qed
    ultimately show ?thesis
      by linarith
  qed
  obtain \<kappa>0 where k0: "bij_betw \<kappa>0 {0..<6} {0..<6}" and k0i: "\<kappa>0 ` R i0 = {0..<card (R i0)}"
    using perm_to_initial[OF sub[of i0]] i0 by auto
  have inj0: "inj_on \<kappa>0 {0..<6}"
    by (rule bij_betw_imp_inj_on[OF k0])
  define R' where "R' i = \<kappa>0 ` R i" for i
  have R'sub: "R' i \<subseteq> {0..<6}" if "i < 6" for i
    unfolding R'_def using bij_betw_imp_surj_on[OF k0] sub[OF that] by auto
  have R'card: "card (R' i) = d i" if "i < 6" for i
    unfolding R'_def d_def using card_image[OF inj_on_subset[OF inj0 sub[OF that]]] by simp
  have R'inj: "inj_on R' {0..<6}"
  proof (rule inj_onI)
    fix i j
    assume "i \<in> {0..<6}" "j \<in> {0..<6}" "R' i = R' j"
    then have "R i = R j"
      using inj_on_image_eq_iff[OF inj0 sub sub] unfolding R'_def by auto
    then show "i = j"
      using distinct_rows \<open>i \<in> {0..<6}\<close> \<open>j \<in> {0..<6}\<close> by auto
  qed
  define S where "S = R' ` {0..<6}"
  have card6: "card S = 6"
    unfolding S_def using card_image[OF R'inj] by simp
  have sumS: "(\<Sum>A\<in>S. card A) = 16"
  proof -
    have "(\<Sum>A\<in>S. card A) = (\<Sum>i\<in>{0..<6}. card (R' i))"
      unfolding S_def using sum.reindex[OF R'inj, where g = card] by (simp add: o_def)
    also have "\<dots> = (\<Sum>i\<in>{0..<6}. d i)"
      using R'card by simp
    also have "\<dots> = 16"
      using sum16 unfolding d_def by simp
    finally show ?thesis .
  qed
  have Sprops: "A \<in> S \<Longrightarrow> A \<subseteq> {0..<6} \<and> 1 \<le> card A \<and> card A \<le> k" for A
  proof -
    assume "A \<in> S"
    then obtain i where i: "i < 6" "A = R' i"
      unfolding S_def by auto
    have "d i \<le> k"
      unfolding k_def using max[of i] i(1) by (simp add: atLeast0LessThan)
    then show ?thesis
      using R'sub[OF i(1)] R'card[OF i(1)] deg[OF i(1)] i(2) by simp
  qed
  have FinS: "{0..<k} \<in> S"
  proof -
    have "R' i0 = {0..<k}"
      unfolding R'_def k_def d_def using k0i by simp
    then show ?thesis
      unfolding S_def using i0 by auto
  qed
  have pwS: "card (A \<inter> B) \<le> 1" if "A \<in> S" "B \<in> S" "A \<noteq> B" for A B
  proof -
    from that(1,2) obtain i j where ij: "i < 6" "j < 6" "A = R' i" "B = R' j"
      unfolding S_def by auto
    then have "i \<noteq> j"
      using that(3) by blast
    have "A \<inter> B = \<kappa>0 ` (R i \<inter> R j)"
      unfolding ij R'_def using inj_on_image_Int[OF inj0 sub sub] ij by simp
    then have "card (A \<inter> B) = card (R i \<inter> R j)"
      using card_image[OF inj_on_subset[OF inj0, of "R i \<inter> R j"]] sub[OF ij(1)] by auto
    then show ?thesis
      using pw[OF ij(1,2) \<open>i \<noteq> j\<close>] by simp
  qed
  obtain ks where ks: "length ks = 6" "distinct ks" "\<forall>x\<in>set ks. x < 6"
    and img: "\<And>r. r \<in> set ref_lists \<Longrightarrow> (\<lambda>j. ks ! j) ` set r \<in> S"
    using family_classification[OF Sprops card6 k34 FinS pwS sumS] by auto
  define \<phi> where "\<phi> j = ks ! j" for j
  have phi: "bij_betw \<phi> {0..<6} {0..<6}"
  proof -
    have inj: "inj_on \<phi> {0..<6}"
      using ks(1,2) unfolding \<phi>_def inj_on_def by (auto simp: nth_eq_iff_index_eq)
    have "\<phi> ` {0..<6} \<subseteq> {0..<6}"
      using ks unfolding \<phi>_def by auto
    then show ?thesis
      unfolding bij_betw_def using inj endo_inj_surj[of "{0..<6}" \<phi>] by auto
  qed
  have exM: "\<forall>i\<in>{0..<6}. \<exists>m. m \<in> {0..<6} \<and> R' m = \<phi> ` set (ref_lists ! i)"
  proof
    fix i :: nat
    assume i: "i \<in> {0..<6}"
    have "ref_lists ! i \<in> set ref_lists"
      using i length_ref_lists by simp
    then have "\<phi> ` set (ref_lists ! i) \<in> S"
      using img unfolding \<phi>_def by blast
    then show "\<exists>m. m \<in> {0..<6} \<and> R' m = \<phi> ` set (ref_lists ! i)"
      unfolding S_def by auto
  qed
  obtain \<rho> where \<rho>: "\<And>i. i \<in> {0..<6} \<Longrightarrow> \<rho> i \<in> {0..<6} \<and> R' (\<rho> i) = \<phi> ` set (ref_lists ! i)"
    using bchoice[OF exM] by blast
  define \<kappa> where "\<kappa> j = inv_into {0..<6} \<kappa>0 (\<phi> j)" for j
  have kap: "bij_betw \<kappa> {0..<6} {0..<6}"
  proof -
    have "bij_betw (inv_into {0..<6} \<kappa>0 \<circ> \<phi>) {0..<6} {0..<6}"
      by (rule bij_betw_trans[OF phi bij_betw_inv_into[OF k0]])
    moreover have "\<kappa> = inv_into {0..<6} \<kappa>0 \<circ> \<phi>"
      unfolding \<kappa>_def by auto
    ultimately show ?thesis
      by simp
  qed
  have rho_inj: "inj_on \<rho> {0..<6}"
  proof (rule inj_onI)
    fix i j
    assume ij: "i \<in> {0..<6}" "j \<in> {0..<6}" "\<rho> i = \<rho> j"
    have "set (ref_lists ! i) \<subseteq> {0..<6}" "set (ref_lists ! j) \<subseteq> {0..<6}"
      using ij ref_lists_range unfolding list_all_iff by auto
    moreover have "\<phi> ` set (ref_lists ! i) = \<phi> ` set (ref_lists ! j)"
      using \<rho>[OF ij(1)] \<rho>[OF ij(2)] ij(3) by auto
    ultimately have "set (ref_lists ! i) = set (ref_lists ! j)"
      using inj_on_image_eq_iff[OF bij_betw_imp_inj_on[OF phi]] by blast
    then show "i = j"
      using ref_distinct ij by auto
  qed
  have rho_bij: "bij_betw \<rho> {0..<6} {0..<6}"
  proof -
    have into: "\<rho> ` {0..<6} \<subseteq> {0..<6}"
      using \<rho> by auto
    have "\<rho> ` {0..<6} = {0..<6}"
      by (rule endo_inj_surj[OF _ into rho_inj]) simp
    then show ?thesis
      unfolding bij_betw_def using rho_inj by simp
  qed
  have "R (\<rho> i) = \<kappa> ` set (ref_lists ! i)" if "i < 6" for i
  proof -
    have mem: "\<rho> i \<in> {0..<6}"
      using \<rho> that by simp
    have "R (\<rho> i) = inv_into {0..<6} \<kappa>0 ` \<kappa>0 ` R (\<rho> i)"
      using inv_into_image_cancel[OF inj0 sub[of "\<rho> i"]] mem by simp
    also have "\<dots> = inv_into {0..<6} \<kappa>0 ` (\<phi> ` set (ref_lists ! i))"
      using \<rho> that unfolding R'_def by simp
    also have "\<dots> = \<kappa> ` set (ref_lists ! i)"
      unfolding \<kappa>_def by (simp add: image_image)
    finally show ?thesis .
  qed
  then show ?thesis
    using rho_bij kap by blast
qed

subsection \<open>Tables of cells\<close>

text \<open>Every set of 16 cells of the 6 by 6 grid without a rectangle is the image of the reference table by a
  permutation of the rows and one of the columns. Reason: its six rows satisfy the hypotheses of
  \<open>rows_classification\<close>: two rows with two columns in common are a rectangle, and the sum of the binomials
  is bounded by the number of pairs of columns.\<close>

theorem c4_free_6_6_card_16_unique:
  fixes E :: "(nat \<times> nat) set"
  assumes sub: "E \<subseteq> {0..<6} \<times> {0..<6}" and free: "c4_free E" and card: "card E = 16"
  shows "\<exists>\<rho> \<kappa>. bij_betw \<rho> {0..<6} {0..<6} \<and> bij_betw \<kappa> {0..<6} {0..<6} \<and>
    E = (\<lambda>(i, j). (\<rho> i, \<kappa> j)) ` ref_table"
proof -
  have fin: "finite (row_cells E i)" for i
    by (rule finite_subset[OF row_cells_subset[OF sub]]) simp
  have pw: "card (row_cells E i \<inter> row_cells E j) \<le> 1" if "i \<noteq> j" for i j
  proof -
    have "\<forall>a1\<in>row_cells E i \<inter> row_cells E j. \<forall>a2\<in>row_cells E i \<inter> row_cells E j. a1 = a2"
    proof (intro ballI, rule ccontr)
      fix a1 a2
      assume "a1 \<in> row_cells E i \<inter> row_cells E j" "a2 \<in> row_cells E i \<inter> row_cells E j" "a1 \<noteq> a2"
      then show False
        using free that unfolding c4_free_def row_cells_def by blast
    qed
    then show ?thesis
      using card_le_Suc0_iff_eq[of "row_cells E i \<inter> row_cells E j"] fin by simp
  qed
  have sum16: "(\<Sum>i\<in>{0..<6}. card (row_cells E i)) = 16"
    using card_eq_sum_row_cells[OF sub] card by simp
  have ch: "(\<Sum>i\<in>{0..<6}. card (row_cells E i) choose 2) \<le> 15"
    using sum_choose_two_le[OF sub free] by (simp add: choose_two)
  obtain \<rho> \<kappa> where r: "bij_betw \<rho> {0..<6} {0..<6}" and c: "bij_betw \<kappa> {0..<6} {0..<6}"
    and eq: "\<forall>i<6. row_cells E (\<rho> i) = \<kappa> ` set (ref_lists ! i)"
    using rows_classification[of "row_cells E", OF row_cells_subset[OF sub] pw sum16 ch] by blast
  have "E = (\<lambda>(i, j). (\<rho> i, \<kappa> j)) ` ref_table"
  proof
    show "E \<subseteq> (\<lambda>(i, j). (\<rho> i, \<kappa> j)) ` ref_table"
    proof
      fix p
      assume p: "p \<in> E"
      obtain i j where pij: "p = (i, j)"
        by (cases p)
      have i6: "i \<in> {0..<6}" and j: "j \<in> row_cells E i"
        using p sub pij unfolding row_cells_def by auto
      have "i \<in> \<rho> ` {0..<6}"
        using i6 bij_betw_imp_surj_on[OF r] by simp
      then obtain i' where i': "i' \<in> {0..<6}" "\<rho> i' = i"
        by (auto simp: image_iff eq_commute)
      then have "j \<in> \<kappa> ` set (ref_lists ! i')"
        using eq j by auto
      then obtain j' where "j' \<in> set (ref_lists ! i')" "j = \<kappa> j'"
        by blast
      then show "p \<in> (\<lambda>(i, j). (\<rho> i, \<kappa> j)) ` ref_table"
        using i' pij unfolding ref_table_def by force
    qed
    show "(\<lambda>(i, j). (\<rho> i, \<kappa> j)) ` ref_table \<subseteq> E"
    proof
      fix p
      assume "p \<in> (\<lambda>(i, j). (\<rho> i, \<kappa> j)) ` ref_table"
      then obtain i j where "p = (\<rho> i, \<kappa> j)" "i < 6" "j \<in> set (ref_lists ! i)"
        unfolding ref_table_def by auto
      then show "p \<in> E"
        using eq unfolding row_cells_def by force
    qed
  qed
  then show ?thesis
    using r c by blast
qed

end
