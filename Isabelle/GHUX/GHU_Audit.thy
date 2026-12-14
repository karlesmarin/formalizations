(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Checks the dependencies of the 90 declarations of GHU_X_Overlap and rejects
   transitive oracles in the proof of the profile and of its maxima. *)
theory GHU_Audit
  imports GHU_Controls
begin

text \<open>Transitive-oracle audit. Use exact fact names,
  reject missing theorems, and fail the build on any transitive oracle.\<close>

ML \<open>
  local
    fun check n =
      let val thms = Proof_Context.get_thms \<^context> n
          val deps = Thm_Deps.all_oracles thms
      in if null thms then error ("Missing theorem " ^ n)
         else if null deps then () else error ("Oracle in " ^ n)
      end
  in
    val _ = List.app check [
      "peak_neighbourhood",
      "summit_peak",
      "summit_unique",
      "peak_excludes_rise",
      "peak_excludes_fall",
      "peak_between",
      "peak_set_two_iff",
      "first_peak_iff",
      "ghu_profile.rising",
      "ghu_profile.falling",
      "ghu_profile.down_root",
      "ghu_profile.up_root",
      "ghu_profile.main_peak",
      "ghu_profile.no_peak_before",
      "ghu_profile.no_peak_after",
      "ghu_profile.one_peak",
      "ghu_profile.two_peaks",
      "ghu_rational.S_pos",
      "ghu_rational.W_bound",
      "ghu_rational.P_vertex",
      "ghu_rational.Q_product",
      "ghu_rational.Q_pos",
      "ghu_rational.N_deriv",
      "ghu_rational.F_deriv",
      "ghu_rational.N_step",
      "ghu_rational.N_falls",
      "ghu_rational.N_rises",
      "ghu_rational.N_no_turn",
      "ghu_rational.N_negative_witness",
      "ghu_rational.single_regime",
      "ghu_rational.d_pos",
      "ghu_rational.d_sq",
      "ghu_rational.W_pos",
      "ghu_rational.S_large",
      "ghu_rational.split_order",
      "ghu_rational.T_zero",
      "ghu_rational.V_zero",
      "ghu_rational.left_pole",
      "ghu_rational.right_pole",
      "ghu_rational.tail_bound",
      "ghu_rational.N_left",
      "ghu_rational.N_right",
      "ghu_rational.N_middle",
      "ghu_rational.N_U",
      "ghu_rational.threshold",
      "ghu_rational.N_cut_at_equality",
      "ghu_rational.split_dip",
      "ghu_rational.threshold_stationary",
      "ghu_rational.split_main",
      "ghu_rational.split_classification",
      "ghu_rational.rational_classification",
      "peak_pullback",
      "ghu_pairs.g_pos",
      "ghu_pairs.b_pos",
      "ghu_pairs.K_pos",
      "ghu_pairs.double_identity",
      "ghu_pairs.X_dom",
      "ghu_pairs.Y_dom",
      "ghu_pairs.XY",
      "ghu_pairs.YX",
      "ghu_pairs.X_gt",
      "ghu_pairs.X_cont",
      "ghu_pairs.Y_cont",
      "ghu_pairs.diag_pos",
      "ghu_pairs.rho_nonneg",
      "ghu_pairs.cmod_s",
      "ghu_pairs.cmod_factor",
      "ghu_pairs.no_complex_pole",
      "ghu_pairs.gram_norm",
      "ghu_pairs.rational_overlap",
      "ghu_pairs.rho_lt",
      "ghu_pairs.rho_abs_mass",
      "ghu_pairs.rho_le",
      "ghu_pairs.rho_peak",
      "ghu_pairs.X_eq",
      "ghu_pairs.peak_translate",
      "ghu_pairs.summit_transfer",
      "ghu_pairs.all_peaks_transfer",
      "ghu_pairs.overlap_classification",
      "ghu_pairs.overlap_unique",
      "ghu_pairs.overlap_aligned",
      "ghu_pairs.overlap_first_root",
      "ghu_pairs.overlap_two_peaks",
      "ghu_pairs.regime",
      "check_AA",
      "check_BA",
      "check_AB",
      "check_BB",
      "check_zero_at_start",
      "check_threshold"
    ]
  end
\<close>

end
