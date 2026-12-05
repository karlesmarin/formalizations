(*  Title:      Pencil_Square_Rat.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    The reduction of Pencil_Square_Nat for tables of rational numbers.  The hypotheses are statements on rationals
    over bounded index ranges (decidable by evaluation); the conclusion is on the real numbers
    (via of_rat, i.e. real_of_rat).
*)

theory Pencil_Square_Rat
  imports Pencil_Square_Nat
begin

lemma sum_sparse:
  fixes h :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes dist: "distinct L" and bnd: "\<forall>p\<in>set L. fst p < n \<and> snd p < n"
    and zero: "\<forall>a\<in>{..<n}. \<forall>c\<in>{..<n}. (a, c) \<notin> set L \<longrightarrow> h a c = 0"
  shows "(\<Sum>a<n. \<Sum>c<n. h a c) = sum_list (map (\<lambda>p. h (fst p) (snd p)) L)"
proof -
  have "(\<Sum>a<n. \<Sum>c<n. h a c) = (\<Sum>p\<in>{..<n} \<times> {..<n}. h (fst p) (snd p))"
    by (simp add: sum.cartesian_product case_prod_unfold)
  also have "\<dots> = (\<Sum>p\<in>set L. h (fst p) (snd p))"
  proof (rule sum.mono_neutral_right)
    show "finite ({..<n} \<times> {..<n})" by simp
    show "set L \<subseteq> {..<n} \<times> {..<n}" using bnd by auto
    show "\<forall>p\<in>{..<n} \<times> {..<n} - set L. h (fst p) (snd p) = 0" using zero by auto
  qed
  also have "\<dots> = sum_list (map (\<lambda>p. h (fst p) (snd p)) L)"
    by (simp add: sum_list_distinct_conv_sum_set dist)
  finally show ?thesis .
qed

theorem pencil_square_rat:
  fixes rn :: "'n::finite \<Rightarrow> nat" and rm :: "'m::finite \<Rightarrow> nat"
    and gq dq Lq Rq Qq :: "nat \<Rightarrow> nat \<Rightarrow> rat" and ddq :: "nat \<Rightarrow> rat"
  assumes in_n: "idx rn n" and in_m: "idx rm m"
    and hG: "\<forall>a\<in>{..<n}. \<forall>b\<in>{..<n}. gq a b = (\<Sum>k\<in>{..<m}. ddq k * Lq k a * Lq k b)"
    and pos: "\<forall>k\<in>{..<m}. 0 < ddq k"
    and hR: "\<forall>k\<in>{..<m}. \<forall>l\<in>{..<m}. (\<Sum>i\<in>{..<n}. Lq k i * Rq i l) = (if k = l then 1 else 0)"
    and hD: "\<forall>a\<in>{..<n}. \<forall>b\<in>{..<n}. dq a b = (\<Sum>k\<in>{..<m}. Qq a k * Lq k b)"
    and sD: "\<forall>a\<in>{..<n}. \<forall>b\<in>{..<n}. dq a b = dq b a"
    and nz: "\<exists>a\<in>{..<n}. \<exists>b\<in>{..<n}. dq a b \<noteq> 0"
  shows "\<exists>s b. \<forall>w. (\<Sum>a<n. \<Sum>c<n. (real_of_rat (gq a c) + s * real_of_rat (dq a c)) * w a * w c)
      = (\<Sum>k<m - 1. (\<Sum>i<n. b k i * w i)^2)"
proof -
  have hG': "real_of_rat (gq a b) = (\<Sum>k<m. real_of_rat (ddq k) * real_of_rat (Lq k a) * real_of_rat (Lq k b))"
    if "a < n" "b < n" for a b
  proof -
    have "gq a b = (\<Sum>k<m. ddq k * Lq k a * Lq k b)" using hG that by simp
    then have "real_of_rat (gq a b) = real_of_rat (\<Sum>k<m. ddq k * Lq k a * Lq k b)" by (rule arg_cong)
    then show ?thesis by (simp add: of_rat_sum of_rat_mult)
  qed
  have hD': "real_of_rat (dq a b) = (\<Sum>k<m. real_of_rat (Qq a k) * real_of_rat (Lq k b))"
    if "a < n" "b < n" for a b
  proof -
    have "dq a b = (\<Sum>k<m. Qq a k * Lq k b)" using hD that by simp
    then have "real_of_rat (dq a b) = real_of_rat (\<Sum>k<m. Qq a k * Lq k b)" by (rule arg_cong)
    then show ?thesis by (simp add: of_rat_sum of_rat_mult)
  qed
  have hR': "(\<Sum>i<n. real_of_rat (Lq k i) * real_of_rat (Rq i l)) = (if k = l then 1 else 0)"
    if "k < m" "l < m" for k l
  proof -
    have "(\<Sum>i<n. Lq k i * Rq i l) = (if k = l then 1 else 0)" using hR that by simp
    then have "real_of_rat (\<Sum>i<n. Lq k i * Rq i l) = real_of_rat (if k = l then 1 else 0)" by (rule arg_cong)
    then show ?thesis by (simp add: of_rat_sum of_rat_mult)
  qed
  have pos': "0 < real_of_rat (ddq k)" if "k < m" for k
    using pos that by (simp add: zero_less_of_rat_iff)
  have sD': "real_of_rat (dq a b) = real_of_rat (dq b a)" if "a < n" "b < n" for a b
    using sD that by auto
  have nz': "\<exists>a<n. \<exists>b<n. real_of_rat (dq a b) \<noteq> 0" using nz by auto
  show ?thesis
    using pencil_square_nat[OF in_n in_m hG' pos' hR' hD' sD' nz'] by blast
qed

end
