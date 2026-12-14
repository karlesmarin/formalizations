(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Checks the four combinations of alignment and number of maxima,
   together with the double-peak threshold and the stationary case at the origin. *)
theory GHU_Controls
  imports GHU_Physical
begin

text \<open>Concrete checks of the four possible regimes. The equal-splitting
  cases have A=0. At equality the two-peak test must be strict.\<close>

definition has_two_peaks :: "(real \<Rightarrow> real) \<Rightarrow> bool" where
  "has_two_peaks f \<longleftrightarrow> (\<exists>x y. peak f 0 x \<and> peak f 0 y \<and> x \<noteq> y)"

context ghu_pairs
begin

lemma regime:
  "(summit rho 0 0 \<longleftrightarrow> profile.N 1 \<le> 0) \<and>
   (has_two_peaks rho \<longleftrightarrow> 64 < (u^2-4)*(v^2-4))"
  using overlap_aligned overlap_two_peaks unfolding has_two_peaks_def by blast
end

interpretation AA: ghu_pairs 1 1 1 1 by unfold_locales simp_all
interpretation BA: ghu_pairs 1 1 1 3 by unfold_locales simp_all
interpretation AB: ghu_pairs 1 1 4 4 by unfold_locales simp_all
interpretation BB: ghu_pairs 1 1 3 6 by unfold_locales simp_all
interpretation edge: ghu_pairs 1 1 "sqrt 12" "sqrt 12" by unfold_locales simp_all

lemma check_AA: "summit AA.rho 0 0 \<and> \<not> has_two_peaks AA.rho"
  using AA.regime
  unfolding AA.profile.N_def AA.profile.P_def AA.profile.W_def AA.profile.S_def
  unfolding AA.a_def AA.b_def AA.u_def AA.v_def AA.g_def
  by (simp add: power_divide)

lemma check_BA: "\<not> summit BA.rho 0 0 \<and> \<not> has_two_peaks BA.rho"
  using BA.regime
  unfolding BA.profile.N_def BA.profile.P_def BA.profile.W_def BA.profile.S_def
  unfolding BA.a_def BA.b_def BA.u_def BA.v_def BA.g_def
  by (simp add: power_divide)

lemma check_AB: "summit AB.rho 0 0 \<and> has_two_peaks AB.rho"
  using AB.regime
  unfolding AB.profile.N_def AB.profile.P_def AB.profile.W_def AB.profile.S_def
  unfolding AB.a_def AB.b_def AB.u_def AB.v_def AB.g_def
  by (simp add: power_divide)

lemma check_BB: "\<not> summit BB.rho 0 0 \<and> has_two_peaks BB.rho"
  using BB.regime
  unfolding BB.profile.N_def BB.profile.P_def BB.profile.W_def BB.profile.S_def
  unfolding BB.a_def BB.b_def BB.u_def BB.v_def BB.g_def
  by (simp add: power_divide)

interpretation zero_at_start: ghu_rational "sqrt 5 - 2" 1
proof
  have "sqrt ((2::real)^2) < sqrt 5" by (rule real_sqrt_less_mono) simp
  then have h: "2 < sqrt 5" by simp
  show "0 \<le> sqrt 5-2" using h by linarith
  show "0 \<le> (1::real)" by simp
  show "0 < sqrt 5-2 + 1" using h by linarith
qed

lemma check_zero_at_start: "zero_at_start.N 1 = 0 \<and> summit zero_at_start.F 1 1"
proof -
  have n: "zero_at_start.N 1 = 0"
    unfolding zero_at_start.N_def zero_at_start.P_def zero_at_start.W_def zero_at_start.S_def
    by (simp add: algebra_simps power2_eq_square)
  obtain p where p: "first_peak zero_at_start.N p" "summit zero_at_start.F 1 p"
    using zero_at_start.rational_classification by blast
  have "p = 1" using first_peak_iff[OF p(1)] n by simp
  then show ?thesis using p(2) n by simp
qed

lemma check_threshold: "\<not> has_two_peaks edge.rho"
  unfolding has_two_peaks_def edge.overlap_two_peaks
  unfolding edge.u_def edge.v_def edge.g_def by simp

end
