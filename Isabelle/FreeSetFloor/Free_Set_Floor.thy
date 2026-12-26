(*  Title:      Free_Set_Floor.thy
    Author:     Carles Marín, 2026
*)

section \<open>A time floor for leaving a free set of states\<close>

theory Free_Set_Floor
  imports "HOL-Analysis.Analysis" "Complex_Bounded_Operators.Complex_Inner_Product0"
begin

text \<open>
  A control problem splits into a free part, which maps a set \<open>F\<close> of unit vectors to itself, and a
  bounded part of norm at most \<open>J\<close>. In the interaction picture of the free part the state is a curve
  of unit vectors with speed at most \<open>J\<close>; here such a curve, starting in \<open>F\<close>, is the hypothesis,
  and the passage to the interaction picture is not formalized. If a symmetric involution \<open>S\<close>,
  \<open>\<langle>S u, v\<rangle> = \<langle>u, S v\<rangle>\<close>, is nonnegative on \<open>F\<close> and the unit target \<open>t\<close> is odd,
  \<open>S t = - t\<close>, then \<open>t\<close> is at angle at least \<open>\<pi>/4\<close> from \<open>F\<close>, and reaching overlap at least
  \<open>1 - e\<close> with \<open>t\<close> (\<open>e \<le> 2\<close>) takes \<open>J T \<ge> \<pi>/4 - arccos (1 - e)\<close>. The space is any complex inner product space, of any dimension.
\<close>

subsection \<open>An odd target and a nonnegative free set\<close>

lemma odd_overlap:
  fixes S :: "'a::complex_inner \<Rightarrow> 'a"
  assumes sym: "\<And>u v. cinner (S u) v = cinner u (S v)" and invol: "\<And>u. S (S u) = u"
    and nt: "norm t = 1" and ng: "norm g = 1" and odd: "S t = - t"
    and pos: "0 \<le> Re (cinner g (S g))"
  shows "(cmod (cinner t g))\<^sup>2 \<le> 1 / 2"
proof -
  define w where "w = g - S g"
  have a: "cinner t (S g) = - cinner t g"
    using sym[of t g] odd by simp
  have b: "cinner t w = 2 * cinner t g"
    by (simp add: w_def cinner_diff_right a)
  have c: "cinner (S g) (S g) = cinner g g"
    by (simp add: sym invol)
  have gg: "cinner g g = 1"
    using power2_norm_eq_cinner[of g] ng by simp
  have "(norm w)\<^sup>2 = Re (cinner w w)"
    by (rule power2_norm_eq_cinner')
  also have "cinner w w = 2 - 2 * cinner g (S g)"
    using c gg sym[of g g] by (simp add: w_def cinner_diff_left cinner_diff_right)
  finally have wn: "(norm w)\<^sup>2 \<le> 2"
    using pos by simp
  have "cmod (cinner t w) \<le> norm w"
    using Cauchy_Schwarz_ineq2[of t w] nt by simp
  then have "2 * cmod (cinner t g) \<le> norm w"
    by (simp add: b norm_mult)
  then have "(2 * cmod (cinner t g))\<^sup>2 \<le> (norm w)\<^sup>2"
    by (intro power_mono) auto
  then show ?thesis
    using wn by (simp add: power_mult_distrib)
qed

subsection \<open>The Fubini--Study angle\<close>

definition fs_angle :: "'a::complex_inner \<Rightarrow> 'a \<Rightarrow> real"
  where "fs_angle u v = arccos (cmod (cinner u v))"

lemma cmod_cinner_le_1:
  fixes u v :: "'a::complex_inner"
  assumes "norm u = 1" "norm v = 1"
  shows "cmod (cinner u v) \<le> 1"
  using Cauchy_Schwarz_ineq2[of u v] assms by simp

lemma cmod_cinner_commute:
  fixes u v :: "'a::complex_inner"
  shows "cmod (cinner u v) = cmod (cinner v u)"
  by (metis cinner_commute complex_mod_cnj)

lemma fs_angle_commute: "fs_angle u v = fs_angle v u"
  unfolding fs_angle_def by (subst cmod_cinner_commute) (rule refl)

lemma norm_projection:
  fixes u v :: "'a::complex_inner"
  assumes "norm u = 1" "norm v = 1"
  shows "norm (u - scaleC (cinner v u) v) = sqrt (1 - (cmod (cinner u v))\<^sup>2)"
proof -
  have uu: "cinner u u = 1" and vv: "cinner v v = 1"
    using power2_norm_eq_cinner[of u] power2_norm_eq_cinner[of v] assms by simp_all
  have c: "cnj (cinner v u) = cinner u v"
    by (metis cinner_commute)
  have "(norm (u - scaleC (cinner v u) v))\<^sup>2
      = Re (cinner (u - scaleC (cinner v u) v) (u - scaleC (cinner v u) v))"
    by (rule power2_norm_eq_cinner')
  also have "cinner (u - scaleC (cinner v u) v) (u - scaleC (cinner v u) v)
      = 1 - cinner u v * cnj (cinner u v)"
    using c by (simp add: cinner_diff_left cinner_diff_right uu vv flip: c)
  also have "\<dots> = complex_of_real (1 - (cmod (cinner u v))\<^sup>2)"
    by (simp add: complex_norm_square[symmetric])
  finally have "(norm (u - scaleC (cinner v u) v))\<^sup>2 = 1 - (cmod (cinner u v))\<^sup>2"
    by simp
  then show ?thesis
    by (metis norm_ge_zero real_sqrt_unique)
qed

lemma fs_angle_triangle:
  fixes u v w :: "'a::complex_inner"
  assumes u: "norm u = 1" and v: "norm v = 1" and w: "norm w = 1"
  shows "fs_angle u w \<le> fs_angle u v + fs_angle v w"
proof -
  define p where "p = cmod (cinner u v)"
  define q where "q = cmod (cinner v w)"
  have p: "0 \<le> p" "p \<le> 1" and q: "0 \<le> q" "q \<le> 1"
    using cmod_cinner_le_1 assms by (auto simp: p_def q_def)
  define u' where "u' = u - scaleC (cinner v u) v"
  define w' where "w' = w - scaleC (cinner v w) v"
  have vv: "cinner v v = 1"
    using power2_norm_eq_cinner[of v] v by simp
  have c: "cnj (cinner v u) = cinner u v"
    by (metis cinner_commute)
  have e: "cinner u' w' = cinner u w - cinner u v * cinner v w"
    by (simp add: u'_def w'_def cinner_diff_left cinner_diff_right vv c algebra_simps)
  have "cmod (cinner u' w') \<le> norm u' * norm w'"
    by (rule Cauchy_Schwarz_ineq2)
  also have "norm u' = sqrt (1 - p\<^sup>2)"
    unfolding u'_def p_def by (rule norm_projection[OF u v])
  also have "norm w' = sqrt (1 - q\<^sup>2)"
    unfolding w'_def q_def using norm_projection[OF w v] by (metis cmod_cinner_commute)
  finally have h: "cmod (cinner u w - cinner u v * cinner v w) \<le> sqrt (1 - p\<^sup>2) * sqrt (1 - q\<^sup>2)"
    unfolding e .
  have "p * q - cmod (cinner u w) \<le> cmod (cinner u v * cinner v w - cinner u w)"
    using norm_triangle_ineq2[of "cinner u v * cinner v w" "cinner u w"]
    by (simp add: p_def q_def norm_mult)
  then have key: "p * q - sqrt (1 - p\<^sup>2) * sqrt (1 - q\<^sup>2) \<le> cmod (cinner u w)"
    using h by (simp add: norm_minus_commute)
  have cs: "cos (arccos p + arccos q) = p * q - sqrt (1 - p\<^sup>2) * sqrt (1 - q\<^sup>2)"
    using p q by (simp add: cos_add sin_arccos)
  have ap: "0 \<le> arccos p" "arccos p \<le> pi / 2" and aq: "0 \<le> arccos q" "arccos q \<le> pi / 2"
    using p q arccos_lbound[of p] arccos_lbound[of q] arccos_le_pi2[of p] arccos_le_pi2[of q]
    by simp_all
  have "arccos (cmod (cinner u w)) \<le> arccos (cos (arccos p + arccos q))"
    using key cs cmod_cinner_le_1[OF u w] cos_ge_minus_one[of "arccos p + arccos q"]
    by (intro arccos_le_arccos) simp_all
  also have "\<dots> = arccos p + arccos q"
    using ap aq by (intro arccos_cos) auto
  finally show ?thesis
    by (simp add: fs_angle_def p_def q_def)
qed

lemma fs_angle_chord:
  fixes u v :: "'a::complex_inner"
  assumes u: "norm u = 1" and v: "norm v = 1" and d: "norm (u - v) \<le> c" and c: "c < 2"
  shows "fs_angle u v \<le> c / sqrt (1 - c\<^sup>2 / 4)"
proof -
  have c0: "0 \<le> c"
    using d norm_ge_zero order_trans by blast
  have uu: "cinner u u = 1" and vv: "cinner v v = 1"
    using power2_norm_eq_cinner[of u] power2_norm_eq_cinner[of v] u v by simp_all
  have r: "Re (cinner v u) = Re (cinner u v)"
    by (metis cinner_commute complex_cnj(1) complex_surj cnj.simps(1))
  have "(norm (u - v))\<^sup>2 = 2 - 2 * Re (cinner u v)"
    using power2_norm_eq_cinner'[of "u - v"] r by (simp add: cinner_diff_left cinner_diff_right uu vv)
  moreover have "(norm (u - v))\<^sup>2 \<le> c\<^sup>2"
    using d by (intro power_mono) auto
  ultimately have "1 - c\<^sup>2 / 2 \<le> Re (cinner u v)"
    by simp
  also have "\<dots> \<le> cmod (cinner u v)"
    by (rule complex_Re_le_cmod)
  finally have h: "1 - c\<^sup>2 / 2 \<le> cmod (cinner u v)" .
  define y where "y = arcsin (c / 2)"
  have y: "0 \<le> y" "y \<le> pi / 2" "sin y = c / 2"
    using c0 c arcsin_ubound[of "c / 2"] arcsin_nonneg[of "c / 2"] by (simp_all add: y_def)
  have cy: "cos (2 * y) = 1 - c\<^sup>2 / 2"
    by (simp add: cos_double_sin y power2_eq_square)
  have c2: "c\<^sup>2 \<le> 4"
    using power_mono[of c 2 2] c0 c by simp
  have "fs_angle u v \<le> arccos (cos (2 * y))"
    unfolding fs_angle_def cy
    using h cmod_cinner_le_1[OF u v] c2 by (intro arccos_le_arccos) auto
  also have "\<dots> = 2 * y"
    using y by (intro arccos_cos) auto
  also have "y = arctan ((c / 2) / sqrt (1 - (c / 2)\<^sup>2))"
    unfolding y_def using c0 c by (intro arcsin_arctan) auto
  also have "\<dots> \<le> (c / 2) / sqrt (1 - (c / 2)\<^sup>2)"
    using c0 c2 by (intro arctan_le_self divide_nonneg_nonneg real_sqrt_ge_zero)
      (auto simp: power_divide)
  finally show ?thesis
    by (simp add: power_divide)
qed

subsection \<open>A unit curve of speed at most \<open>J\<close>\<close>

theorem fs_angle_curve:
  fixes f :: "real \<Rightarrow> 'a::complex_inner"
  assumes J: "0 \<le> J" and T: "0 \<le> T"
    and n: "\<And>t. 0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> norm (f t) = 1"
    and L: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> norm (f s - f t) \<le> J * (t - s)"
  shows "fs_angle (f 0) (f T) \<le> J * T"
proof -
  define c where "c N = J * T / real N" for N :: nat
  have bound: "fs_angle (f 0) (f T) \<le> J * T / sqrt (1 - (c N)\<^sup>2 / 4)"
    if N: "0 < N" and c2: "c N < 2" for N
  proof -
    define b where "b = c N / sqrt (1 - (c N)\<^sup>2 / 4)"
    have R: "0 < real N"
      using N by simp
    have pt: "0 \<le> real m * (T / N)" "real m * (T / N) \<le> T" if "m \<le> N" for m
    proof -
      show "0 \<le> real m * (T / N)"
        using T by simp
      have "real m * (T / N) \<le> real N * (T / N)"
        using that T by (intro mult_right_mono) auto
      then show "real m * (T / N) \<le> T"
        using R by simp
    qed
    have tel: "fs_angle (f 0) (f (real m * (T / N))) \<le> real m * b" if "m \<le> N" for m
      using that
    proof (induction m)
      case 0
      have "cinner (f 0) (f 0) = 1"
        using power2_norm_eq_cinner[of "f 0"] n[of 0] T by simp
      then show ?case
        by (simp add: fs_angle_def)
    next
      case (Suc m)
      have m: "m \<le> N"
        using Suc.prems by simp
      have st: "real (Suc m) * (T / N) - real m * (T / N) = T / N"
        by (simp add: algebra_simps add_divide_distrib)
      have le: "real m * (T / N) \<le> real (Suc m) * (T / N)"
        using T by (intro mult_right_mono) auto
      have n00: "norm (f 0) = 1"
        using n[of 0] T by simp
      have n0: "norm (f (real m * (T / N))) = 1"
        by (rule n[OF pt[OF m]])
      have n1: "norm (f (real (Suc m) * (T / N))) = 1"
        by (rule n[OF pt[OF Suc.prems]])
      have ch: "norm (f (real m * (T / N)) - f (real (Suc m) * (T / N))) \<le> c N"
        using L[OF pt(1)[OF m] le pt(2)[OF Suc.prems]] unfolding st c_def by simp
      have s: "fs_angle (f (real m * (T / N))) (f (real (Suc m) * (T / N))) \<le> b"
        unfolding b_def by (rule fs_angle_chord[OF n0 n1 ch c2])
      have "fs_angle (f 0) (f (real (Suc m) * (T / N)))
          \<le> fs_angle (f 0) (f (real m * (T / N))) + fs_angle (f (real m * (T / N))) (f (real (Suc m) * (T / N)))"
        by (rule fs_angle_triangle[OF n00 n0 n1])
      also have "\<dots> \<le> real m * b + b"
        using Suc.IH[OF m] s by simp
      finally show ?case
        by (simp add: algebra_simps)
    qed
    have "fs_angle (f 0) (f T) \<le> real N * b"
      using tel[of N] R by simp
    also have "real N * b = J * T / sqrt (1 - (c N)\<^sup>2 / 4)"
      using R by (simp add: b_def c_def)
    finally show ?thesis .
  qed
  have c0: "c \<longlonglongrightarrow> 0"
    unfolding c_def by (rule lim_const_over_n)
  have "(\<lambda>N. J * T / sqrt (1 - (c N)\<^sup>2 / 4)) \<longlonglongrightarrow> J * T / sqrt (1 - 0\<^sup>2 / 4)"
    by (intro tendsto_intros c0) auto
  then have lim: "(\<lambda>N. J * T / sqrt (1 - (c N)\<^sup>2 / 4)) \<longlonglongrightarrow> J * T"
    by simp
  have ev: "\<forall>\<^sub>F N in sequentially. fs_angle (f 0) (f T) \<le> J * T / sqrt (1 - (c N)\<^sup>2 / 4)"
  proof -
    have e1: "\<forall>\<^sub>F N in sequentially. c N < 2"
      by (rule order_tendstoD(2)[OF c0]) simp
    have e2: "\<forall>\<^sub>F N in sequentially. 0 < N"
      by (rule eventually_gt_at_top)
    show ?thesis
      by (rule eventually_mono[OF eventually_conj[OF e1 e2]]) (use bound in blast)
  qed
  show ?thesis
    by (rule tendsto_lowerbound[OF lim ev]) simp
qed

subsection \<open>The floor\<close>

text \<open>
  \<open>f\<close> is the state in the interaction picture and \<open>G\<close> the free propagator at the final time.
\<close>

theorem free_set_floor:
  fixes f :: "real \<Rightarrow> 'a::complex_inner" and S G :: "'a \<Rightarrow> 'a"
  assumes F: "\<And>g. g \<in> F \<Longrightarrow> norm g = 1"
    and sym: "\<And>u v. cinner (S u) v = cinner u (S v)" and invol: "\<And>u. S (S u) = u"
    and pos: "\<And>g. g \<in> F \<Longrightarrow> 0 \<le> Re (cinner g (S g))"
    and J: "0 \<le> J" and T: "0 \<le> T"
    and n: "\<And>t. 0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> norm (f t) = 1"
    and L: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> norm (f s - f t) \<le> J * (t - s)"
    and start: "f 0 \<in> F"
    and G: "\<And>u v. cinner (G u) (G v) = cinner u v" and GF: "\<And>g. g \<in> F \<Longrightarrow> G g \<in> F"
    and nt: "norm t = 1" and odd: "S t = - t"
    and e: "1 - e \<le> cmod (cinner t (G (f T)))" and e2: "e \<le> 2"
  shows "pi / 4 - arccos (1 - e) \<le> J * T"
proof -
  have g: "G (f 0) \<in> F"
    by (rule GF[OF start])
  have "(norm (G (f T)))\<^sup>2 = (norm (f T))\<^sup>2"
    by (simp add: power2_norm_eq_cinner' G)
  then have "(norm (G (f T)))\<^sup>2 = 1\<^sup>2"
    using n[of T] T by simp
  then have nG: "norm (G (f T)) = 1"
    by (rule power2_eq_imp_eq) simp_all
  have "(cmod (cinner t (G (f 0))))\<^sup>2 \<le> 1 / 2"
    by (rule odd_overlap[OF sym invol nt F[OF g] odd pos[OF g]])
  then have "cmod (cinner t (G (f 0))) \<le> sqrt (1 / 2)"
    by (rule real_le_rsqrt)
  also have "sqrt (1 / 2) = cos (pi / 4)"
    by (simp add: cos_45 real_sqrt_divide field_simps)
  finally have "arccos (cos (pi / 4)) \<le> fs_angle t (G (f 0))"
    unfolding fs_angle_def by (intro arccos_le_arccos) (auto intro: order_trans[OF _ norm_ge_zero])
  then have "pi / 4 \<le> fs_angle t (G (f 0))"
    by (simp add: arccos_cos)
  also have "\<dots> \<le> fs_angle t (G (f T)) + fs_angle (G (f T)) (G (f 0))"
    by (rule fs_angle_triangle[OF nt nG F[OF g]])
  also have "fs_angle (G (f T)) (G (f 0)) = fs_angle (f 0) (f T)"
    by (metis G fs_angle_def fs_angle_commute)
  also have "\<dots> \<le> J * T"
    by (rule fs_angle_curve[OF J T n L])
  also have "fs_angle t (G (f T)) \<le> arccos (1 - e)"
    unfolding fs_angle_def using e e2 cmod_cinner_le_1[OF nt nG] by (intro arccos_le_arccos) auto
  finally show ?thesis
    by simp
qed

end
