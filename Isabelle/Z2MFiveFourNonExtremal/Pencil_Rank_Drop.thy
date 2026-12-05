(*  Title:      Pencil_Rank_Drop.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    Rank drop on a pencil: if A is symmetric positive definite and B is symmetric and non-zero, some
    A + s B is positive semidefinite and singular.
*)

theory Pencil_Rank_Drop
  imports "HOL-Analysis.Analysis"
begin

definition qf :: "real^'n^'n \<Rightarrow> real^'n \<Rightarrow> real"
  where "qf M v = inner v (M *v v)"

definition psd :: "real^'n^'n \<Rightarrow> bool"
  where "psd M \<longleftrightarrow> (\<forall>v. 0 \<le> qf M v)"

definition pdef :: "real^'n^'n \<Rightarrow> bool"
  where "pdef M \<longleftrightarrow> (\<forall>v. v \<noteq> 0 \<longrightarrow> 0 < qf M v)"

lemma transpose_add_pl: "transpose (A + B) = transpose A + transpose B"
  by (simp add: vec_eq_iff transpose_def)

lemma transpose_scaleR_pl: "transpose (c *\<^sub>R A) = c *\<^sub>R transpose A"
  by (simp add: vec_eq_iff transpose_def)

lemma transpose_uminus_pl: "transpose (- A) = - transpose A"
  by (simp add: vec_eq_iff transpose_def)

lemma sym_inner:
  fixes M :: "real^'n^'n"
  assumes "transpose M = M"
  shows "inner u (M *v v) = inner v (M *v u)"
proof -
  have "inner u (M *v v) = inner (u v* M) v" by (simp add: dot_lmul_matrix)
  also have "u v* M = transpose M *v u" by simp
  also have "\<dots> = M *v u" using assms by simp
  finally show ?thesis by (simp add: inner_commute)
qed

lemma qf_pencil: "qf (A + s *\<^sub>R B) v = qf A v + s * qf B v"
  by (simp add: qf_def matrix_vector_mult_add_rdistrib inner_add_right scaleR_matrix_vector_assoc[symmetric] inner_scaleR_right)

lemma psd_pencil_iff: "psd (A + s *\<^sub>R B) \<longleftrightarrow> (\<forall>v. 0 \<le> qf A v + s * qf B v)"
  by (simp add: psd_def qf_pencil)

lemma qf_neg:
  fixes B :: "real^'n^'n"
  shows "qf (- B) v = - qf B v"
proof -
  have "(- B :: real^'n^'n) = 0 + (- 1) *\<^sub>R B" by simp
  then have "qf (- B) v = qf (0 + (- 1) *\<^sub>R B) v" by simp
  also have "\<dots> = qf 0 v + (- 1) * qf B v" by (rule qf_pencil)
  finally show ?thesis by (simp add: qf_def)
qed

lemma qf_scale: "qf M (c *\<^sub>R v) = c^2 * qf M v"
  by (simp add: qf_def matrix_vector_mult_scaleR power2_eq_square)

lemma qf_add:
  assumes "transpose M = M"
  shows "qf M (u + v) = qf M u + qf M v + 2 * inner u (M *v v)"
  using sym_inner[OF assms, of u v]
  by (simp add: qf_def matrix_vector_right_distrib inner_add_left inner_add_right)

lemma psd_kernel:
  fixes M :: "real^'n^'n"
  assumes sym: "transpose M = M" and psd: "psd M" and z: "qf M v = 0"
  shows "M *v v = 0"
proof (rule ccontr)
  assume nz: "M *v v \<noteq> 0"
  let ?u = "M *v v"
  let ?a = "inner ?u ?u"
  let ?c = "qf M ?u"
  have a: "0 < ?a" using nz by simp
  have c: "0 \<le> ?c" using psd unfolding psd_def by blast
  define t where "t = ?a / (?c + ?a)"
  have ca: "0 < ?c + ?a" using a c by linarith
  have t: "0 < t" "t * (?c + ?a) = ?a" using a ca unfolding t_def by (simp_all add: field_simps)
  have vu: "inner v (M *v ?u) = ?a" using sym_inner[OF sym, of v ?u] by simp
  have h1: "qf M ((- t) *\<^sub>R ?u) = t^2 * ?c" using qf_scale[of M "- t" ?u] by simp
  have h2: "inner v (M *v ((- t) *\<^sub>R ?u)) = (- t) * ?a"
  proof -
    have "M *v ((- t) *\<^sub>R ?u) = (- t) *\<^sub>R (M *v ?u)" by (rule matrix_vector_mult_scaleR)
    then have "inner v (M *v ((- t) *\<^sub>R ?u)) = (- t) * inner v (M *v ?u)" by (simp only: inner_scaleR_right)
    then show ?thesis using vu by simp
  qed
  have e: "qf M (v + (- t) *\<^sub>R ?u) = qf M v + qf M ((- t) *\<^sub>R ?u) + 2 * inner v (M *v ((- t) *\<^sub>R ?u))"
    by (rule qf_add[OF sym])
  have eq: "qf M (v + (- t) *\<^sub>R ?u) = t^2 * ?c - 2 * t * ?a"
  proof -
    have "qf M (v + (- t) *\<^sub>R ?u) = 0 + t^2 * ?c + 2 * ((- t) * ?a)" by (simp only: e z h1 h2)
    then show ?thesis by (simp add: algebra_simps)
  qed
  have "t^2 * ?c - 2 * t * ?a = t * (t * ?c - 2 * ?a)" by (simp add: power2_eq_square algebra_simps)
  moreover have "t * ?c - 2 * ?a = - ?a - t * ?a" using t(2) by (simp add: algebra_simps)
  moreover have "t * (- ?a - t * ?a) < 0"
  proof -
    have ta: "0 < t * ?a" using t(1) a by (rule mult_pos_pos)
    have neg: "- ?a - t * ?a < 0" using a ta by linarith
    show ?thesis using t(1) neg by (rule mult_pos_neg)
  qed
  ultimately have "qf M (v + (- t) *\<^sub>R ?u) < 0" using eq by simp
  then show False using psd unfolding psd_def by (meson not_less)
qed

lemma bdd_qf:
  fixes B :: "real^'n^'n"
  shows "\<exists>K>0. \<forall>v. \<bar>qf B v\<bar> \<le> K * inner v v"
proof -
  have "bounded_linear (\<lambda>v. B *v v)" by (rule matrix_vector_mul_bounded_linear)
  then obtain K where K: "0 < K" "\<forall>v. norm (B *v v) \<le> norm v * K"
    using bounded_linear.pos_bounded by blast
  have "\<bar>qf B v\<bar> \<le> K * inner v v" for v
  proof -
    have "\<bar>qf B v\<bar> \<le> norm v * norm (B *v v)" unfolding qf_def by (rule Cauchy_Schwarz_ineq2)
    also have "\<dots> \<le> norm v * (norm v * K)" using K(2) by (intro mult_left_mono) simp_all
    finally show ?thesis by (simp add: power2_eq_square algebra_simps dot_square_norm)
  qed
  with K(1) show ?thesis by blast
qed

lemma psd_margin:
  fixes M :: "real^'n^'n"
  assumes sym: "transpose M = M" and psd: "psd M" and ns: "\<forall>v. v \<noteq> 0 \<longrightarrow> M *v v \<noteq> 0"
  shows "\<exists>m>0. \<forall>v. m * inner v v \<le> qf M v"
proof (cases "\<exists>v::real^'n. v \<noteq> 0")
  case False
  then have "\<forall>v::real^'n. v = 0" by blast
  then show ?thesis by (intro exI[of _ 1]) (auto simp: qf_def)
next
  case True
  then obtain w :: "real^'n" where w: "w \<noteq> 0" by blast
  let ?S = "{v::real^'n. norm v = 1}"
  have "compact ?S" using compact_sphere[of "0::real^'n" 1] by (simp add: sphere_def dist_norm)
  moreover have "?S \<noteq> {}"
  proof -
    have "(1 / norm w) *\<^sub>R w \<in> ?S" using w by (simp add: norm_scaleR)
    then show ?thesis by blast
  qed
  moreover have "continuous_on ?S (qf M)"
    unfolding qf_def by (intro continuous_intros)
  ultimately obtain v0 where v0: "v0 \<in> ?S" "\<forall>y\<in>?S. qf M v0 \<le> qf M y"
    using continuous_attains_inf by blast
  have v0ne: "v0 \<noteq> 0" using v0(1) by auto
  have pos: "0 < qf M v0"
  proof (rule ccontr)
    assume "\<not> 0 < qf M v0"
    then have "qf M v0 = 0" using psd unfolding psd_def by (meson antisym not_less)
    then have "M *v v0 = 0" using psd_kernel[OF sym psd] by blast
    then show False using ns v0ne by blast
  qed
  show ?thesis
  proof (intro exI[of _ "qf M v0"] conjI allI)
    show "0 < qf M v0" by (rule pos)
  next
    fix v :: "real^'n"
    show "qf M v0 * inner v v \<le> qf M v"
    proof (cases "v = 0")
      case True then show ?thesis by (simp add: qf_def)
    next
      case False
      let ?u = "(1 / norm v) *\<^sub>R v"
      have "?u \<in> ?S" using False by (simp add: norm_scaleR)
      then have "qf M v0 \<le> qf M ?u" using v0(2) by blast
      then have "qf M v0 \<le> (1 / norm v)^2 * qf M v" by (simp add: qf_scale)
      then have "qf M v0 * (norm v)^2 \<le> qf M v" using False by (simp add: field_simps power_divide)
      then show ?thesis by (simp add: dot_square_norm)
    qed
  qed
qed

lemma pencil_rank_drop_pos:
  fixes A B :: "real^'n^'n" and w :: "real^'n"
  assumes sA: "transpose A = A" and sB: "transpose B = B" and A: "pdef A" and w: "0 < qf B w"
  shows "\<exists>s. psd (A + s *\<^sub>R B) \<and> (\<exists>v. v \<noteq> 0 \<and> (A + s *\<^sub>R B) *v v = 0)"
proof -
  define S where "S = {s. psd (A + s *\<^sub>R B)}"
  have w0: "w \<noteq> 0" using w by (auto simp: qf_def)
  have S0: "0 \<in> S" using A unfolding S_def psd_def pdef_def
    by (auto simp: qf_def) (metis inner_zero_left le_less)
  have bnd: "\<forall>s\<in>S. - qf A w / qf B w \<le> s"
  proof
    fix s assume "s \<in> S"
    then have "0 \<le> qf A w + s * qf B w" unfolding S_def psd_pencil_iff by simp
    then show "- qf A w / qf B w \<le> s" using w by (simp add: field_simps)
  qed
  then have bb: "bdd_below S" by (intro bdd_belowI) blast
  define s0 where "s0 = Inf S"
  have low: "\<forall>s\<in>S. s0 \<le> s" unfolding s0_def using bb by (simp add: cInf_lower)
  have inS: "s0 \<in> S"
  proof -
    have "0 \<le> qf A v + s0 * qf B v" for v
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have X: "qf A v + s0 * qf B v < 0" by simp
      define c where "c = \<bar>qf B v\<bar> + 1"
      have c: "0 < c" unfolding c_def by simp
      define e where "e = - (qf A v + s0 * qf B v) / (2 * c)"
      have e: "0 < e" unfolding e_def using X c by (simp add: field_simps)
      have "s0 < s0 + e" using e by simp
      then obtain s where s: "s \<in> S" "s < s0 + e" using cInf_lessD[of S] S0 unfolding s0_def by blast
      have s0s: "s0 \<le> s" using low s(1) by blast
      have "0 \<le> qf A v + s * qf B v" using s(1) unfolding S_def psd_pencil_iff by simp
      moreover have "(s - s0) * qf B v \<le> e * c"
      proof -
        have "(s - s0) * qf B v \<le> (s - s0) * \<bar>qf B v\<bar>" using s0s by (intro mult_left_mono) simp_all
        also have "\<dots> \<le> e * \<bar>qf B v\<bar>" using s(2) by (intro mult_right_mono) simp_all
        also have "\<dots> \<le> e * c" using e unfolding c_def by (intro mult_left_mono) simp_all
        finally show ?thesis .
      qed
      moreover have "e * c = - (qf A v + s0 * qf B v) / 2" using c unfolding e_def by (simp add: field_simps)
      ultimately show False using X by (simp add: algebra_simps)
    qed
    then show ?thesis unfolding S_def psd_pencil_iff by simp
  qed
  have psd0: "psd (A + s0 *\<^sub>R B)" using inS unfolding S_def by simp
  have sym0: "transpose (A + s0 *\<^sub>R B) = A + s0 *\<^sub>R B"
    using sA sB by (simp add: transpose_add_pl transpose_scaleR_pl)
  show ?thesis
  proof (intro exI[of _ s0] conjI psd0)
    show "\<exists>v. v \<noteq> 0 \<and> (A + s0 *\<^sub>R B) *v v = 0"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have ns: "\<forall>v. v \<noteq> 0 \<longrightarrow> (A + s0 *\<^sub>R B) *v v \<noteq> 0" by blast
      obtain m where m: "0 < m" "\<forall>v. m * inner v v \<le> qf (A + s0 *\<^sub>R B) v"
        using psd_margin[OF sym0 psd0 ns] by blast
      obtain K where K: "0 < K" "\<forall>v. \<bar>qf B v\<bar> \<le> K * inner v v" using bdd_qf by blast
      define d where "d = m / (2 * K)"
      have d: "0 < d" unfolding d_def using m(1) K(1) by simp
      have "s0 - d \<in> S"
        unfolding S_def psd_def
      proof (intro CollectI allI)
        fix v :: "real^'n"
        have "qf (A + (s0 - d) *\<^sub>R B) v = qf (A + s0 *\<^sub>R B) v - d * qf B v"
        proof -
          have e1: "qf (A + (s0 - d) *\<^sub>R B) v = qf A v + (s0 - d) * qf B v" by (rule qf_pencil)
          have e2: "qf (A + s0 *\<^sub>R B) v = qf A v + s0 * qf B v" by (rule qf_pencil)
          show ?thesis using e1 e2 by (simp add: algebra_simps)
        qed
        moreover have "d * qf B v \<le> d * (K * inner v v)"
          using K(2) d by (intro mult_left_mono) (simp_all add: abs_le_iff)
        moreover have "d * (K * inner v v) = (m * inner v v) / 2" unfolding d_def using K(1) by (simp add: field_simps)
        moreover have "0 \<le> m * inner v v" using m(1) by (intro mult_nonneg_nonneg) simp_all
        ultimately show "0 \<le> qf (A + (s0 - d) *\<^sub>R B) v" using m(2)[rule_format, of v] by linarith
      qed
      then have "s0 \<le> s0 - d" using low by blast
      then show False using d by simp
    qed
  qed
qed

lemma exists_nonzero_form:
  fixes B :: "real^'n^'n"
  assumes sB: "transpose B = B" and nz: "B \<noteq> 0"
  shows "\<exists>w. qf B w \<noteq> 0"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have z: "\<forall>w. qf B w = 0" by simp
  have "B *v v = 0" for v
  proof -
    have "inner u (B *v v) = 0" for u
    proof -
      have "qf B (u + v) = qf B u + qf B v + 2 * inner u (B *v v)" using qf_add[OF sB] .
      then show ?thesis using z by simp
    qed
    then have "inner (B *v v) (B *v v) = 0" by blast
    then show ?thesis by simp
  qed
  then have "B = 0" by (metis matrix_eq matrix_vector_mult_0)
  with nz show False by simp
qed

theorem pencil_rank_drop:
  fixes A B :: "real^'n^'n"
  assumes sA: "transpose A = A" and sB: "transpose B = B" and A: "pdef A" and nz: "B \<noteq> 0"
  shows "\<exists>s. psd (A + s *\<^sub>R B) \<and> (\<exists>v. v \<noteq> 0 \<and> (A + s *\<^sub>R B) *v v = 0)"
proof -
  obtain w where w: "qf B w \<noteq> 0" using exists_nonzero_form[OF sB nz] by blast
  show ?thesis
  proof (cases "0 < qf B w")
    case True show ?thesis by (rule pencil_rank_drop_pos[OF sA sB A True])
  next
    case False
    then have "0 < qf (- B) w" using w by (simp add: qf_neg)
    moreover have "transpose (- B) = - B" using sB by (simp add: transpose_uminus_pl)
    ultimately obtain s where s: "psd (A + s *\<^sub>R (- B))" "\<exists>v. v \<noteq> 0 \<and> (A + s *\<^sub>R (- B)) *v v = 0"
      using pencil_rank_drop_pos[OF sA _ A, of "- B" w] by blast
    have e: "A + s *\<^sub>R (- B) = A + (- s) *\<^sub>R B" by simp
    show ?thesis using s e by (intro exI[of _ "- s"]) simp
  qed
qed

end
