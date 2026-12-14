(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Integrates the equal-charge and opposite-charge waves over positive proper time.
   With diagonal propagation and constant acceptance, it derives from the temporal Gram
   entry the classification of maxima for equal charges. *)
theory GHU_Time
  imports "GHU_X_Overlap.GHU_Physical" "Laplace_Transform.Existence"
begin

text \<open>Use the existing transform of an exponential from the AFP.
  The two shifts have strictly positive real part even for r=0.\<close>

definition wave :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex" where
  "wave w r m t = exp (t *\<^sub>R - Complex (w/2) m) * of_real (sin (r*t/2))"

definition pair_kernel :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex" where
  "pair_kernel w r m h k n t = wave w r m t * cnj (wave h k n t)"

context ghu_pairs
begin

lemma s_re: "0 < Re (Complex g D)" using g_pos by simp

lemma wave_pair:
  "pair_kernel Gj Dj Mj Gk Dk Mk t =
   exp (t *\<^sub>R - Complex g (Mj-Mk)) * of_real (sin (Dj*t/2) * sin (Dk*t/2))"
proof -
  have h: "t *\<^sub>R - Complex (Gj/2) Mj + cnj (t *\<^sub>R - Complex (Gk/2) Mk)
           = t *\<^sub>R - Complex g (Mj-Mk)"
    unfolding g_def by (intro complex_eqI) (simp_all add: algebra_simps field_simps)
  show ?thesis unfolding pair_kernel_def wave_def
    by (subst h[symmetric]) (simp only: exp_add exp_cnj complex_cnj_mult complex_cnj_complex_of_real of_real_mult mult_ac)
qed

lemma exp_pair_sum:
  fixes r :: real and D :: real
  defines "s \<equiv> Complex g D"
  shows "1 / (s - \<i>* of_real r) + 1 / (s + \<i>* of_real r) = 2* s / (s^2+(of_real r)^2)"
proof -
  have m: "s - \<i>* of_real r \<noteq> 0" and p: "s + \<i>* of_real r \<noteq> 0"
    unfolding s_def using g_pos by (auto dest!: arg_cong[where f=Re])
  have f: "s^2+(of_real r)^2 = (s - \<i>* of_real r)*(s + \<i>* of_real r)"
    by (simp add: ring_distribs power2_eq_square mult_ac)
  show ?thesis unfolding f using m p by (simp add: field_simps)
qed

lemma shifted_pair:
  fixes r :: real
  shows "((\<lambda>t. exp (t *\<^sub>R - Complex g D) * of_real (cos (r*t))) has_integral
      Complex g D / ((Complex g D)^2 + (of_real r)^2)) {0..}"
proof -
  let ?s = "Complex g D"
  let ?a = "\<i>* of_real r"
  have hp: "0 < Re (?s + ?a)" and hm: "0 < Re (?s - ?a)" using g_pos by simp_all
  have p: "((\<lambda>t. exp (t *\<^sub>R - (?s + ?a))) has_integral 1/(?s+?a)) {0..}"
    using has_integral_cexp_minus_to_infinity[OF hp, where c=0] by simp
  have m: "((\<lambda>t. exp (t *\<^sub>R - (?s - ?a))) has_integral 1/(?s-?a)) {0..}"
    using has_integral_cexp_minus_to_infinity[OF hm, where c=0] by simp
  have eq: "(\<lambda>t. exp (t *\<^sub>R - ?s) * of_real (cos (r*t))) =
      (\<lambda>t. (exp (t *\<^sub>R - (?s-?a)) + exp (t *\<^sub>R - (?s+?a)))/2)"
    by (intro ext) (simp only: cos_of_real[symmetric] cos_exp_eq scaleR_conv_of_real of_real_mult;
        simp add: field_simps algebra_simps flip: exp_add)
  have half: "(2*z / w) / 2 = z / w" for z w :: complex by (simp add: divide_simps)
  show ?thesis unfolding eq
    using has_integral_divide[OF has_integral_add[OF m p], of 2]
    by (simp only: exp_pair_sum half)
qed

lemma product_sines:
  "of_real (sin (Dj*t/2) * sin (Dk*t/2)) =
   ((of_real (cos (a*t)) - of_real (cos (b*t)))/2::complex)"
proof -
  have f: "Dj*t/2-Dk*t/2 = a*t" unfolding a_def by (simp add: field_simps)
  have h: "Dj*t/2+Dk*t/2 = b*t" unfolding b_def by (simp add: field_simps)
  show ?thesis by (simp only: sin_times_sin f h of_real_divide of_real_diff of_real_numeral)
qed

lemma two_denominators:
  fixes D :: real
  defines "s \<equiv> Complex g D"
  shows "(s / (s^2+(of_real a)^2)-s / (s^2+(of_real b)^2))/2 = gram D"
proof -
  let ?x = "s^2+(of_real a)^2"
  let ?y = "s^2+(of_real b)^2"
  have nx: "?x \<noteq> 0" and ny: "?y \<noteq> 0" unfolding s_def by (rule no_complex_pole)+
  have ab: "b^2-a^2 = Dj*Dk"
    unfolding a_def b_def by (simp add: field_simps power2_eq_square algebra_simps)
  have diff: "?y-?x = of_real Dj * of_real Dk"
    using arg_cong[OF ab, where f="of_real :: real \<Rightarrow> complex"] by simp
  have frac: "s / ?x-s / ?y = s * (?y-?x)/(?x*?y)" using nx ny by (simp add: field_simps)
  show ?thesis unfolding frac diff unfolding gram_def s_def by (simp add: field_simps)
qed

theorem gram_time_closed:
  "(pair_kernel Gj Dj Mj Gk Dk Mk has_integral gram (Mj-Mk)) {0..}"
proof -
  let ?D = "Mj-Mk"
  let ?f = "\<lambda>r t. exp (t *\<^sub>R - Complex g ?D) * of_real (cos (r*t))"
  have eq: "pair_kernel Gj Dj Mj Gk Dk Mk = (\<lambda>t. (?f a t - ?f b t)/2)"
    by (rule ext) (simp only: wave_pair product_sines; simp add: field_simps)
  show ?thesis unfolding eq
    using has_integral_divide[OF has_integral_diff[OF shifted_pair[where D="?D" and r=a] shifted_pair[where D="?D" and r=b]], of 2]
    by (simp only: two_denominators)
qed

theorem gram_time_open:
  "(pair_kernel Gj Dj Mj Gk Dk Mk has_integral gram (Mj-Mk)) {0<..}"
proof -
  have eq: "(pair_kernel Gj Dj Mj Gk Dk Mk has_integral gram (Mj-Mk)) {0<..}
          \<longleftrightarrow> (pair_kernel Gj Dj Mj Gk Dk Mk has_integral gram (Mj-Mk)) {0..}"
    by (rule has_integral_spike_set_eq; rule negligible_subset[of "{0}"]; force)
  show ?thesis using eq gram_time_closed by blast
qed

end

lemma temporal_diagonal:
  assumes w: "0 < w" and r: "0 < r"
  shows "(pair_kernel w r M w r M has_integral of_real (ghu_pairs.diag w r)) {0<..}"
proof -
  interpret self: ghu_pairs w w r r by unfold_locales (use w r in auto)
  have gram: "self.gram 0 = of_real (self.diag w r)"
  proof -
    have g: "self.g = w" unfolding self.g_def by simp
    have a: "self.a = 0" unfolding self.a_def by simp
    have b: "self.b = r" unfolding self.b_def by simp
    have h: "Complex w 0 = of_real w" by (rule complex_eqI) simp_all
    have wn: "(of_real w :: complex) \<noteq> 0" using w by simp
    show ?thesis unfolding self.gram_def self.diag_def g a b h
      using wn by (simp add: divide_simps power2_eq_square; algebra)
  qed
  show ?thesis using self.gram_time_open[of M M] gram by simp
qed

definition integrated_score :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "integrated_score w r m h k n =
    cmod (integral {0<..} (pair_kernel w r m h k n)) /
    sqrt (Re (integral {0<..} (pair_kernel w r m w r m)) *
          Re (integral {0<..} (pair_kernel h k n h k n)))"

context ghu_pairs
begin

theorem time_overlap:
  "integrated_score Gj Dj Mj Gk Dk Mk = rho (abs (Mj-Mk))"
  using integral_unique[OF gram_time_open[of Mj Mk]]
    integral_unique[OF temporal_diagonal[OF gj dj, of Mj]]
    integral_unique[OF temporal_diagonal[OF gk dk, of Mk]]
  unfolding integrated_score_def rho_abs_mass unfolding rho_def by simp

theorem time_overlap_function:
  "(\<lambda>D. integrated_score Gj Dj (M+D) Gk Dk M) = rho"
  by (rule ext) (simp add: time_overlap rho_abs_mass)

theorem time_classification:
  "\<exists>D. summit (\<lambda>d. integrated_score Gj Dj (M+d) Gk Dk M) 0 D \<and>
       first_peak profile.N (X D) \<and>
       peak_set (\<lambda>d. integrated_score Gj Dj (M+d) Gk Dk M) 0 D
         (64 < (u^2-4)*(v^2-4))"
  unfolding time_overlap_function by (rule overlap_classification)

end

text \<open>Opposite-sign channel from the same propagation model.\<close>
definition wave_os :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex" where
  "wave_os w r m t = exp (t *\<^sub>R - Complex (w/2) m) * of_real (cos (r*t/2))"

definition os_kernel :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex" where
  "os_kernel w r m h k n t = wave_os w r m t * cnj (wave_os h k n t)"

context ghu_pairs
begin

definition gram_os :: "real \<Rightarrow> complex" where
  "gram_os D = Complex g D * (2*(Complex g D)^2 + (of_real a)^2 + (of_real b)^2) /
    (2 * ((Complex g D)^2 + (of_real a)^2) * ((Complex g D)^2 + (of_real b)^2))"

lemma os_two_denominators:
  fixes D :: real
  defines "s \<equiv> Complex g D"
  shows "(s / (s^2+(of_real a)^2)+ s / (s^2+(of_real b)^2))/2 = gram_os D"
proof -
  let ?x = "s^2+(of_real a)^2"
  let ?y = "s^2+(of_real b)^2"
  have nx: "?x \<noteq> 0" and ny: "?y \<noteq> 0" unfolding s_def by (rule no_complex_pole)+
  have frac: "s / ?x + s / ?y = s * (?y+?x)/(?x*?y)" using nx ny by (simp add: field_simps)
  show ?thesis unfolding frac unfolding gram_os_def s_def by (simp add: field_simps algebra_simps)
qed

lemma os_wave_pair:
  "os_kernel Gj Dj Mj Gk Dk Mk t =
   exp (t *\<^sub>R - Complex g (Mj-Mk)) * of_real (cos (Dj*t/2) * cos (Dk*t/2))"
proof -
  have h: "t *\<^sub>R - Complex (Gj/2) Mj + cnj (t *\<^sub>R - Complex (Gk/2) Mk)
           = t *\<^sub>R - Complex g (Mj-Mk)"
    unfolding g_def by (intro complex_eqI) (simp_all add: algebra_simps field_simps)
  show ?thesis unfolding os_kernel_def wave_os_def
    by (subst h[symmetric]) (simp only: exp_add exp_cnj complex_cnj_mult complex_cnj_complex_of_real of_real_mult mult_ac)
qed

lemma product_cosines:
  "of_real (cos (Dj*t/2) * cos (Dk*t/2)) =
   ((of_real (cos (a*t)) + of_real (cos (b*t)))/2::complex)"
proof -
  have f: "Dj*t/2-Dk*t/2 = a*t" unfolding a_def by (simp add: field_simps)
  have h: "Dj*t/2+Dk*t/2 = b*t" unfolding b_def by (simp add: field_simps)
  show ?thesis by (simp only: cos_times_cos f h of_real_divide of_real_add of_real_numeral add.commute)
qed

theorem os_time_closed:
  "(os_kernel Gj Dj Mj Gk Dk Mk has_integral gram_os (Mj-Mk)) {0..}"
proof -
  let ?D = "Mj-Mk"
  let ?f = "\<lambda>r t. exp (t *\<^sub>R - Complex g ?D) * of_real (cos (r*t))"
  have eq: "os_kernel Gj Dj Mj Gk Dk Mk = (\<lambda>t. (?f a t + ?f b t)/2)"
    by (rule ext) (simp only: os_wave_pair product_cosines; simp add: field_simps)
  show ?thesis unfolding eq
    using has_integral_divide[OF has_integral_add[OF shifted_pair[where D="?D" and r=a] shifted_pair[where D="?D" and r=b]], of 2]
    by (simp only: os_two_denominators)
qed

theorem os_time_open:
  "(os_kernel Gj Dj Mj Gk Dk Mk has_integral gram_os (Mj-Mk)) {0<..}"
proof -
  have eq: "(os_kernel Gj Dj Mj Gk Dk Mk has_integral gram_os (Mj-Mk)) {0<..}
          \<longleftrightarrow> (os_kernel Gj Dj Mj Gk Dk Mk has_integral gram_os (Mj-Mk)) {0..}"
    by (rule has_integral_spike_set_eq; rule negligible_subset[of "{0}"]; force)
  show ?thesis using eq os_time_closed by blast
qed

end

lemma os_diagonal:
  assumes w: "0 < w" and r: "0 < r"
  shows "(os_kernel w r M w r M has_integral of_real ((2*w^2+r^2)/(2*w*(w^2+r^2)))) {0<..}"
proof -
  interpret self_os: ghu_pairs w w r r by unfold_locales (use w r in auto)
  have gram: "self_os.gram_os 0 = of_real ((2*w^2+r^2)/(2*w*(w^2+r^2)))"
  proof -
    have g: "self_os.g = w" unfolding self_os.g_def by simp
    have a: "self_os.a = 0" unfolding self_os.a_def by simp
    have b: "self_os.b = r" unfolding self_os.b_def by simp
    have h: "Complex w 0 = of_real w" by (rule complex_eqI) simp_all
    have wn: "(of_real w :: complex) \<noteq> 0" using w by simp
    show ?thesis unfolding self_os.gram_os_def g a b h
      using wn by (simp add: divide_simps power2_eq_square; algebra)
  qed
  show ?thesis using self_os.os_time_open[of M M] gram by simp
qed

theorem single_pair_ratio:
  assumes w: "0 < w" and r: "0 < r"
  shows "Re (integral {0<..} (pair_kernel w r M w r M)) /
         Re (integral {0<..} (os_kernel w r M w r M)) = r^2/(2*w^2+r^2)"
proof -
  interpret same: ghu_pairs w w r r by unfold_locales (use w r in auto)
  have c: "0 < 2*w*(w^2+r^2)" by (intro mult_pos_pos add_pos_pos zero_less_power w r; simp)
  have d: "r^2/(2*w*(w^2+r^2)) / ((2*w^2+r^2)/(2*w*(w^2+r^2))) = r^2/(2*w^2+r^2)"
    using c w by (simp add: divide_simps)
  show ?thesis using integral_unique[OF temporal_diagonal[OF w r, of M]]
     integral_unique[OF os_diagonal[OF w r, of M]]
    unfolding same.diag_def by (simp only: Re_complex_of_real d)
qed

end
