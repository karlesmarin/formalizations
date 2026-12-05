(*  Title:      Pencil_Kernel_Form.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    Rank drop on a pencil with a kernel: if G is symmetric positive semidefinite, D is symmetric and non-zero
    and ker G is contained in ker D, then some G + s D is positive semidefinite and has a kernel vector v
    with G v /= 0.  Reduction to the positive definite case: A = G + P, with P the orthogonal projection onto ker G.
*)

theory Pencil_Kernel_Form
  imports Pencil_Rank_Drop
begin

lemma vec_eq_by_inner:
  fixes a b :: "real^'n"
  assumes "\<And>v. inner a v = inner b v"
  shows "a = b"
proof -
  have "inner (a - b) (a - b) = 0" using assms[of "a - b"] by (simp add: inner_diff_left)
  then show ?thesis by simp
qed

lemma sym_from_inner:
  fixes M :: "real^'n^'n"
  assumes "\<And>u v. inner u (M *v v) = inner v (M *v u)"
  shows "transpose M = M"
proof -
  have "transpose M *v u = M *v u" for u
  proof (rule vec_eq_by_inner)
    fix v :: "real^'n"
    have "inner (transpose M *v u) v = inner (u v* M) v" by simp
    also have "\<dots> = inner u (M *v v)" by (rule dot_lmul_matrix)
    also have "\<dots> = inner v (M *v u)" by (rule assms)
    also have "\<dots> = inner (M *v u) v" by (rule inner_commute)
    finally show "inner (transpose M *v u) v = inner (M *v u) v" .
  qed
  then show ?thesis by (simp add: matrix_eq)
qed

lemma qf_plus: "qf (X + Y) v = qf X v + qf Y v"
  by (simp add: qf_def matrix_vector_mult_add_rdistrib inner_add_right)

theorem pencil_kernel_form:
  fixes G D :: "real^'n^'n"
  assumes sG: "transpose G = G" and sD: "transpose D = D" and pG: "psd G" and nz: "D \<noteq> 0"
    and ker: "\<And>v. G *v v = 0 \<Longrightarrow> D *v v = 0"
  shows "\<exists>s. psd (G + s *\<^sub>R D) \<and> (\<exists>v. (G + s *\<^sub>R D) *v v = 0 \<and> G *v v \<noteq> 0)"
proof -
  define N where "N = {v :: real^'n. G *v v = 0}"
  have subN: "subspace N"
    unfolding N_def subspace_def
    by (simp add: matrix_vector_right_distrib matrix_vector_mult_scaleR)
  have spanN: "span N = N" using subN by simp
  have ex: "\<exists>y. y \<in> N \<and> (\<forall>w\<in>N. inner (x - y) w = 0)" for x
  proof (rule orthogonal_subspace_decomp_exists[of N x])
    fix y z
    assume y: "y \<in> span N" and z: "\<And>w. w \<in> span N \<Longrightarrow> orthogonal z w" and x: "x = y + z"
    have xy: "x - y = z" using x by simp
    show ?thesis
    proof (intro exI[of _ y] conjI ballI)
      show "y \<in> N" using y spanN by simp
    next
      fix w assume "w \<in> N"
      then have "w \<in> span N" by (rule span_base)
      then have "orthogonal z w" by (rule z)
      then show "inner (x - y) w = 0" using xy by (simp add: orthogonal_def)
    qed
  qed
  have uniq: "y = y'" if "y \<in> N" "y' \<in> N" "\<forall>w\<in>N. inner (x - y) w = 0" "\<forall>w\<in>N. inner (x - y') w = 0"
    for x y y'
  proof -
    have "y - y' \<in> N" using subN that(1,2) by (simp add: subspace_diff)
    then have "inner (x - y') (y - y') = 0" "inner (x - y) (y - y') = 0" using that(3,4) by blast+
    have e: "y - y' = (x - y') - (x - y)" by simp
    have "inner (y - y') (y - y') = inner ((x - y') - (x - y)) (y - y')"
      by (rule arg_cong[where f = "\<lambda>z. inner z (y - y')"]) (rule e)
    also have "\<dots> = inner (x - y') (y - y') - inner (x - y) (y - y')" by (rule inner_diff_left)
    also have "\<dots> = 0" using \<open>inner (x - y') (y - y') = 0\<close> \<open>inner (x - y) (y - y') = 0\<close> by simp
    finally have "inner (y - y') (y - y') = 0" .
    then show ?thesis by simp
  qed
  define p where "p x = (SOME y. y \<in> N \<and> (\<forall>w\<in>N. inner (x - y) w = 0))" for x
  have pprop: "p x \<in> N \<and> (\<forall>w\<in>N. inner (x - p x) w = 0)" for x
    unfolding p_def by (rule someI_ex[OF ex])
  have pN: "p x \<in> N" for x using pprop by blast
  have porth: "inner (x - p x) w = 0" if "w \<in> N" for x w using pprop that by blast
  have pchar: "p x = y" if "y \<in> N" "\<forall>w\<in>N. inner (x - y) w = 0" for x y
  proof -
    have "\<forall>w\<in>N. inner (x - p x) w = 0" using porth by blast
    then show ?thesis by (rule uniq[OF pN that(1) _ that(2)])
  qed
  have padd: "p (u + v) = p u + p v" for u v
  proof (rule pchar)
    show "p u + p v \<in> N" using subN pN by (simp add: subspace_add)
    show "\<forall>w\<in>N. inner (u + v - (p u + p v)) w = 0"
    proof
      fix w assume "w \<in> N"
      have e: "u + v - (p u + p v) = (u - p u) + (v - p v)" by simp
      have a: "inner (u - p u) w = 0" by (rule porth[OF \<open>w \<in> N\<close>])
      have b: "inner (v - p v) w = 0" by (rule porth[OF \<open>w \<in> N\<close>])
      show "inner (u + v - (p u + p v)) w = 0" unfolding e inner_add_left using a b by simp
    qed
  qed
  have pscale: "p (c *\<^sub>R u) = c *\<^sub>R p u" for c u
  proof (rule pchar)
    show "c *\<^sub>R p u \<in> N" using subN pN by (simp add: subspace_scale)
    show "\<forall>w\<in>N. inner (c *\<^sub>R u - c *\<^sub>R p u) w = 0"
    proof
      fix w assume "w \<in> N"
      have "c *\<^sub>R u - c *\<^sub>R p u = c *\<^sub>R (u - p u)" by (simp add: scaleR_right_diff_distrib)
      then show "inner (c *\<^sub>R u - c *\<^sub>R p u) w = 0" using porth[OF \<open>w \<in> N\<close>] by simp
    qed
  qed
  have plin: "linear p" using padd pscale by (simp add: linear_iff)
  define P where "P = matrix p"
  have Pp: "P *v x = p x" for x
  proof -
    have "(\<lambda>x. matrix p *v x) = p" by (rule matrix_vector_mul(2)[OF plin])
    then have "(\<lambda>x. matrix p *v x) x = p x" by (rule fun_cong)
    then show ?thesis unfolding P_def by simp
  qed
  have pfix: "p w = w" if "w \<in> N" for w by (rule pchar[OF that]) simp
  have psym: "inner (p x) y = inner x (p y)" for x y
  proof -
    have "inner (p x) y = inner (p x) (p y)" using porth[OF pN, of y x] by (simp add: inner_commute inner_diff_left inner_diff_right)
    moreover have "inner x (p y) = inner (p x) (p y)" using porth[OF pN, of x y] by (simp add: inner_commute inner_diff_left inner_diff_right)
    ultimately show ?thesis by simp
  qed
  have sP: "transpose P = P"
  proof (rule sym_from_inner)
    fix u v :: "real^'n"
    show "inner u (P *v v) = inner v (P *v u)" using psym[of u v] by (simp add: Pp inner_commute)
  qed
  have qP: "qf P v = inner (p v) (p v)" for v
  proof -
    have "inner (v - p v) (p v) = 0" by (rule porth[OF pN])
    then show ?thesis by (simp add: qf_def Pp inner_diff_left)
  qed
  have Dp: "D *v p x = 0" for x using ker pN[of x] unfolding N_def by simp
  have Gp: "G *v p x = 0" for x using pN[of x] unfolding N_def by simp
  define A where "A = G + P"
  have sA: "transpose A = A" unfolding A_def using sG sP by (simp add: transpose_add_pl)
  have pdA: "pdef A"
    unfolding pdef_def
  proof (intro allI impI)
    fix v :: "real^'n" assume v: "v \<noteq> 0"
    have g0: "0 \<le> qf G v" using pG unfolding psd_def by blast
    have p0: "0 \<le> qf P v" using qP by simp
    show "0 < qf A v"
    proof (rule ccontr)
      assume "\<not> 0 < qf A v"
      moreover have "qf A v = qf G v + qf P v" unfolding A_def by (rule qf_plus)
      ultimately have "qf G v + qf P v \<le> 0" by simp
      then have z1: "qf G v = 0" and z2: "qf P v = 0" using g0 p0 by linarith+
      have "G *v v = 0" using psd_kernel[OF sG pG z1] .
      then have "v \<in> N" unfolding N_def by simp
      then have "p v = v" by (rule pfix)
      moreover have "inner (p v) (p v) = 0" using z2 qP[of v] by linarith
      then have "p v = 0" by simp
      ultimately show False using v by simp
    qed
  qed
  obtain s where s: "psd (A + s *\<^sub>R D)" and v: "\<exists>v. v \<noteq> 0 \<and> (A + s *\<^sub>R D) *v v = 0"
    using pencil_rank_drop[OF sA sD pdA nz] by blast
  have psdG: "psd (G + s *\<^sub>R D)"
    unfolding psd_def
  proof
    fix w :: "real^'n"
    define r where "r = w - p w"
    have wr: "w = r + p w" unfolding r_def by simp
    have pr: "p r = 0"
    proof (rule pchar)
      show "(0 :: real^'n) \<in> N" unfolding N_def by simp
      show "\<forall>w'\<in>N. inner (r - 0) w' = 0" using porth by (simp add: r_def)
    qed
    have qGr: "qf G w = qf G r"
    proof -
      have "qf G w = qf G (r + p w)" using wr by (rule arg_cong[where f = "qf G"])
      also have "\<dots> = qf G r + qf G (p w) + 2 * inner r (G *v p w)" by (rule qf_add[OF sG])
      also have "\<dots> = qf G r" by (simp add: qf_def Gp)
      finally show ?thesis .
    qed
    have qDr: "qf D w = qf D r"
    proof -
      have "qf D w = qf D (r + p w)" using wr by (rule arg_cong[where f = "qf D"])
      also have "\<dots> = qf D r + qf D (p w) + 2 * inner r (D *v p w)" by (rule qf_add[OF sD])
      also have "\<dots> = qf D r" by (simp add: qf_def Dp)
      finally show ?thesis .
    qed
    have qPr: "qf P r = 0" by (simp add: qP pr)
    have eqq: "qf (A + s *\<^sub>R D) r = qf G r + qf P r + s * qf D r"
    proof -
      have "qf (A + s *\<^sub>R D) r = qf A r + s * qf D r" by (rule qf_pencil)
      moreover have "qf A r = qf G r + qf P r" unfolding A_def by (rule qf_plus)
      ultimately show ?thesis by simp
    qed
    have nn: "0 \<le> qf (A + s *\<^sub>R D) r" using s unfolding psd_def by blast
    have fin: "qf (G + s *\<^sub>R D) w = qf G r + s * qf D r" by (simp add: qf_pencil qGr qDr)
    show "0 \<le> qf (G + s *\<^sub>R D) w" using fin eqq qPr nn by linarith
  qed
  obtain v where v0: "v \<noteq> 0" and hv: "(A + s *\<^sub>R D) *v v = 0" using v by blast
  have hv2: "G *v v + P *v v + s *\<^sub>R (D *v v) = 0"
    using hv unfolding A_def by (simp add: matrix_vector_mult_add_rdistrib scaleR_matrix_vector_assoc[symmetric])
  have pv0: "p v = 0"
  proof -
    have a: "inner (p v) (G *v v) = 0" using sym_inner[OF sG, of "p v" v] Gp by simp
    have b: "inner (p v) (D *v v) = 0" using sym_inner[OF sD, of "p v" v] Dp by simp
    have c: "inner (p v) (P *v v) = inner (p v) (p v)" by (simp add: Pp)
    have "inner (p v) (G *v v + P *v v + s *\<^sub>R (D *v v)) = 0" using hv2 by simp
    then have "inner (p v) (p v) = 0" using a b c by (simp add: inner_add_right)
    then show ?thesis by simp
  qed
  have Pv0: "P *v v = 0" by (simp add: Pp pv0)
  have k: "(G + s *\<^sub>R D) *v v = 0"
    using hv2 Pv0 by (simp add: matrix_vector_mult_add_rdistrib scaleR_matrix_vector_assoc[symmetric])
  have "G *v v \<noteq> 0"
  proof
    assume "G *v v = 0"
    then have "v \<in> N" unfolding N_def by simp
    then have "p v = v" by (rule pfix)
    with pv0 v0 show False by simp
  qed
  with psdG k show ?thesis by blast
qed

end
