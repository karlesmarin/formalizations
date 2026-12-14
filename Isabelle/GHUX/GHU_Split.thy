(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Studies the regime delta > 0 of the rational profile. Locates the global
   maximum and distinguishes a second peak from a stationary tangency. *)
theory GHU_Split
  imports GHU_Rational
begin

context ghu_rational
begin

definition d :: real where "d = sqrt (delta/12)"
definition L :: real where "L = S/2-d"
definition U :: real where "U = S/2+d"
definition T :: real where "T = (S-sqrt delta)/2"
definition V :: real where "V = (S+sqrt delta)/2"

context
  assumes split: "0 < delta"
begin

lemma d_pos: "0 < d" using split unfolding d_def by simp
lemma d_sq: "delta = 12*d^2" using split unfolding d_def by simp

lemma W_pos: "0 < W" using S_pos split unfolding delta_def by linarith

lemma S_large: "8 < S"
proof (rule ccontr)
  assume "\<not> 8 < S"
  then have "S*S \<le> 8*S" by (intro mult_right_mono; use S_pos in linarith)
  then show False using W_bound split unfolding delta_def power2_eq_square by linarith
qed

lemma split_order: "1 < T" "T < L" "L < U" "U < V"
proof -
  have s: "delta < (S-2)^2" using S_large W_bound unfolding delta_def
    by (simp add: algebra_simps power2_eq_square; linarith)
  have "sqrt delta < abs (S-2)" using real_sqrt_less_mono[OF s] by simp
  then show "1 < T" unfolding T_def using S_large by (simp add: abs_if split: if_splits; linarith)
  have "0 < d^2" by (intro zero_less_power d_pos)
  then have "(2*d)^2 < delta" using d_sq by (simp add: power_mult_distrib; linarith)
  then have "sqrt ((2*d)^2) < sqrt delta" by (rule real_sqrt_less_mono)
  then have "abs (2*d) < sqrt delta" by (simp only: real_sqrt_abs)
  then have "2*d < sqrt delta" using abs_ge_self[of "2*d"] by linarith
  then have k: "2*d < sqrt delta" .
  show "T < L" unfolding T_def L_def using k by (simp add: field_simps; linarith)
  show "L < U" unfolding L_def U_def using d_pos by linarith
  show "U < V" unfolding U_def V_def using k by (simp add: field_simps; linarith)
qed

lemma T_zero: "P T = 0"
proof -
  have "2*T-S = -sqrt delta" unfolding T_def by (simp add: field_simps algebra_simps)
  then have "(2*T-S)^2 = delta" using split by simp
  then show ?thesis using P_vertex[of T] by linarith
qed

lemma V_zero: "P V = 0"
proof -
  have "2*V-S = sqrt delta" unfolding V_def by (simp add: field_simps algebra_simps)
  then have "(2*V-S)^2 = delta" using split by simp
  then show ?thesis using P_vertex[of V] by linarith
qed

lemma left_pole: "N T < 0" unfolding N_def using W_pos T_zero by simp
lemma right_pole: "N V < 0" unfolding N_def using W_pos V_zero by simp

lemma tail_bound: "T < x \<Longrightarrow> F x < F T"
proof -
  assume tx: "T < x"
  have t: "1 < T" by (rule split_order)
  have h: "0 \<le> T*(P x)^2" by (intro mult_nonneg_nonneg zero_le_power2; use t in linarith)
  have k: "0 < 4*W*(x-T)" by (intro mult_pos_pos W_pos; use tx in linarith)
  have eq: "T*Q x-x*Q T = T*(P x)^2 + 4*W*(x-T)"
    unfolding Q_def using T_zero by (simp add: algebra_simps)
  have pos: "0 < Q x" "0 < Q T" by (intro Q_pos; use t tx in linarith)+
  show ?thesis unfolding F_def by (simp only: pos_divide_less_eq[OF pos(1)] times_divide_eq_left pos_less_divide_eq[OF pos(2)]; use h k eq in linarith)
qed


lemma N_left:
  assumes a: "1 \<le> x" and b: "x < y" and c: "y \<le> L"
  shows "N y < N x"
proof (rule N_falls[OF a b])
  fix z assume z: "x < z" "z < y"
  have "2*d < S-2*z" using c z unfolding L_def by linarith
  then have "(2*d)^2 < (S-2*z)^2" using d_pos by (intro power_strict_mono; linarith)
  then show "delta < 3*(2*z-S)^2" using d_sq
    by (simp add: algebra_simps power2_eq_square; linarith)
qed

lemma N_right:
  assumes a: "U \<le> x" and b: "x < y"
  shows "N y < N x"
proof -
  have xp: "1 \<le> x" using a split_order by linarith
  show ?thesis
  proof (rule N_falls[OF xp b])
    fix z assume z: "x < z" "z < y"
    have "2*d < 2*z-S" using a z unfolding U_def by (simp add: field_simps algebra_simps)
    then have "(2*d)^2 < (2*z-S)^2" using d_pos by (intro power_strict_mono; linarith)
    then show "delta < 3*(2*z-S)^2" using d_sq by (simp add: power_mult_distrib; linarith)
  qed
qed

lemma N_middle:
  assumes a: "L \<le> x" and b: "x < y" and c: "y \<le> U"
  shows "N x < N y"
proof -
  have xp: "1 \<le> x" using a split_order by linarith
  show ?thesis
  proof (rule N_rises[OF xp b])
    fix z assume z: "x < z" "z < y"
    have "abs (2*z-S) < 2*d" using a z c unfolding L_def U_def by (simp only: abs_less_iff; linarith)
    then have "(abs (2*z-S))^2 < (2*d)^2" by (intro power_strict_mono; simp)
    then show "3*(2*z-S)^2 < delta" using d_sq by (simp add: power_mult_distrib; linarith)
  qed
qed


lemma N_U:
  "N U = 4*(d-2)*(3*d^2*(d+2)+S*(d^2+2*d+4))"
proof -
  have wh: "W = 12*d^2 + 8*S" using d_sq unfolding delta_def by linarith
  have du: "2*U-S = 2*d" unfolding U_def by (simp add: field_simps algebra_simps)
  have pu: "P U = -2*d^2" using P_vertex[of U] d_sq by (simp add: du power_mult_distrib; linarith)
  show ?thesis unfolding N_def pu du wh unfolding U_def
    by (simp add: algebra_simps power2_eq_square field_simps)
qed

lemma threshold: "0 < N U \<longleftrightarrow> 48 < delta"
proof -
  have a: "0 < 3*d^2*(d+2)+S*(d^2+2*d+4)"
    by (intro add_pos_pos mult_pos_pos zero_less_power S_pos d_pos; simp)
  have f: "0 < N U \<longleftrightarrow> 2 < d" using a unfolding N_U by (simp add: zero_less_mult_iff)
  have k: "2 < d \<longleftrightarrow> 48 < delta"
  proof
    assume h: "2 < d"
    have "(2::real)^2 < d^2" by (intro power_strict_mono h; simp)
    then have "4 < d^2" by simp
    then show "48 < delta" using d_sq by linarith
  next
    assume h: "48 < delta"
    show "2 < d"
    proof (rule ccontr)
      assume "\<not> 2 < d"
      then have "d^2 \<le> (2::real)^2" using d_pos by (intro power_mono; linarith)
      then have "d^2 \<le> 4" by simp
      then show False using h d_sq by linarith
    qed
  qed
  show ?thesis using f k by blast
qed

lemma N_cut_at_equality:
  assumes eq: "delta = 48"
  shows "N U = 0"
proof -
  have "d = 2" unfolding d_def eq by simp
  then show ?thesis unfolding N_U by simp
qed

lemma split_dip: "N L < 0"
  using N_left[OF less_imp_le[OF split_order(1)] split_order(2) order.refl] left_pole by linarith

text \<open>At equality the later stationary point is neither a maximum nor
  a minimum. This statement concerns the rational profile in x.\<close>
lemma threshold_stationary:
  assumes eq: "delta = 48"
  shows "1 < U" "(F has_real_derivative 0) (at U)"
        "\<not> peak F 1 U" "\<not> peak (\<lambda>x. - F x) 1 U"
proof -
  have lu: "1 \<le> L" using split_order by linarith
  have n0: "N U = 0" by (rule N_cut_at_equality[OF eq])
  show u: "1 < U" using split_order by linarith
  show "(F has_real_derivative 0) (at U)" using F_deriv[OF less_imp_le[OF u]] n0 by simp
  show "\<not> peak F 1 U"
  proof
    assume pk: "peak F 1 U"
    show False
    proof (rule profile.no_peak_after[OF pk lu split_order(3)])
      fix z assume z: "L < z" "z < U"
      show "N z < 0" using N_middle[OF less_imp_le[OF z(1)] z(2) order.refl] n0 by linarith
    qed
  qed
  show "\<not> peak (\<lambda>x. - F x) 1 U"
  proof
    assume pk: "peak (\<lambda>x. - F x) 1 U"
    have tail: "N z < 0" if "U < z" for z using N_right[OF order.refl that] n0 by linarith
    have xu: "U < U+1" by simp
    show False
    proof (rule peak_excludes_rise[OF pk xu])
      fix y assume y: "U < y" "y < U + 1"
      have "F y < F U" by (rule profile.falling[OF less_imp_le[OF u] y(1)]) (rule tail)
      then show "- F U < - F y" by simp
    qed
  qed
qed

lemma split_main:
  obtains p where "1 \<le> p" "p < T" "first_peak N p" "summit F 1 p"
    "\<And>x. 1 < x \<Longrightarrow> x < p \<Longrightarrow> 0 < N x"
    "\<And>x. p < x \<Longrightarrow> x \<le> L \<Longrightarrow> N x < 0"
proof -
  have dec: "N y < N x" if "1 \<le> x" "x < y" "y \<le> T" for x y
    by (rule N_left[OF that(1-2)]) (use that split_order in linarith)
  obtain p where p: "1 \<le> p" "p < T" "first_peak N p" "summit F 1 p"
    "\<And>x. 1 < x \<Longrightarrow> x < p \<Longrightarrow> 0 < N x"
    "\<And>x. p < x \<Longrightarrow> x \<le> T \<Longrightarrow> N x < 0"
    by (rule profile.main_peak[OF split_order(1) left_pole dec tail_bound]; blast)
  have neg: "N x < 0" if "p < x" "x \<le> L" for x
  proof (cases "x \<le> T")
    case True
    show ?thesis by (rule p(6)[OF that(1) True])
  next
    case False
    have "T < x" using False by linarith
    then show ?thesis using left_pole N_left[OF less_imp_le[OF split_order(1)] _ that(2)] by linarith
  qed
  show thesis by (rule that[OF p(1-5) neg])
qed


lemma split_classification:
  shows "\<exists>p. first_peak N p \<and> summit F 1 p \<and> peak_set F 1 p (48 < delta)"
proof -
  obtain p where p: "1 \<le> p" "p < T" "first_peak N p" "summit F 1 p"
    "\<And>x. 1 < x \<Longrightarrow> x < p \<Longrightarrow> 0 < N x"
    "\<And>x. p < x \<Longrightarrow> x \<le> L \<Longrightarrow> N x < 0"
    by (rule split_main; blast)
  have pk: "peak_set F 1 p (48 < delta)"
  proof (cases "0 < N U")
    case False
    have mid: "N z < 0" if "p < z" "z < U" for z
    proof (cases "z \<le> L")
      case True
      show ?thesis by (rule p(6)[OF that(1) True])
    next
      case False
      have "L \<le> z" using False by linarith
      have "N z < N U" by (rule N_middle[OF \<open>L \<le> z\<close> that(2) order.refl])
      then show ?thesis using \<open>\<not> 0 < N U\<close> by linarith
    qed
    have tail: "N z < 0" if "U < z" for z using N_right[OF order.refl that] False by linarith
    have pu: "p < U" using p(2) split_order by linarith
    have "peak_set F 1 p False" by (rule profile.one_peak[OF p(4) pu p(5) mid tail])
    then show ?thesis using False threshold by simp
  next
    case True
    obtain w where w: "L < w" "w < U" "N w = 0"
      by (rule profile.up_root[OF split_order(3) split_dip True])
    obtain q where q: "U < q" "q < V" "N q = 0"
      by (rule profile.down_root[OF split_order(4) True right_pole])
    have mid: "N z < 0" if "p < z" "z < w" for z
    proof (cases "z \<le> L")
      case True
      show ?thesis by (rule p(6)[OF that(1) True])
    next
      case False
      have "L \<le> z" using False by linarith
      show ?thesis using N_middle[OF \<open>L \<le> z\<close> that(2) less_imp_le[OF w(2)]] w(3) by linarith
    qed
    have climb: "0 < N z" if "w < z" "z < q" for z
    proof (cases "z \<le> U")
      case True
      show ?thesis using N_middle[OF less_imp_le[OF w(1)] that(1) True] w(3) by linarith
    next
      case False
      have "U \<le> z" using False by linarith
      show ?thesis using N_right[OF \<open>U \<le> z\<close> that(2)] q(3) by linarith
    qed
    have tail: "N z < 0" if "q < z" for z using N_right[OF less_imp_le[OF q(1)] that] q(3) by linarith
    have pw: "p < w" and wq: "w < q" using p(2) split_order w q by linarith+
    have "peak_set F 1 p True" by (rule profile.two_peaks[OF p(4) pw wq p(5) mid climb tail])
    then show ?thesis using True threshold by simp
  qed
  show ?thesis using p(3-4) pk by blast
qed

end

theorem rational_classification:
  "\<exists>p. first_peak N p \<and> summit F 1 p \<and> peak_set F 1 p (48 < delta)"
proof (cases "0 < delta")
  case True
  show ?thesis by (rule split_classification[OF True])
next
  case False
  have "delta \<le> 0" using False by linarith
  have "\<not> 48 < delta" using False by linarith
  then show ?thesis using single_regime[OF \<open>delta \<le> 0\<close>] by simp
qed

end
end
