(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Obtains the derivative of the rational overlap profile and proves that
   the denominator is positive. Settles the regime delta <= 0. *)
theory GHU_Rational
  imports GHU_Profile
begin

text \<open>The polynomial data need only 0 \<le> A, 0 \<le> B and 0 < A+B.
  In particular A=0 (equal splittings) is allowed.\<close>

locale ghu_rational =
  fixes A B :: real
  assumes a0: "0 \<le> A" and b0: "0 \<le> B" and total: "0 < A+B"
begin

definition S :: real where "S = A+B"
definition W :: real where "W = (B-A)^2"
definition delta :: real where "delta = W-8*S"
definition P :: "real \<Rightarrow> real" where "P x = (x-A)*(x-B)+2*S"
definition Q :: "real \<Rightarrow> real" where "Q x = (P x)^2+4*W*(x-1)"
definition N :: "real \<Rightarrow> real" where "N x = P x*(P x-2*x*(2*x-S))-4*W"
definition F :: "real \<Rightarrow> real" where "F x = x / Q x"

lemma S_pos: "0 < S" using total unfolding S_def .
lemma W_bound: "W \<le> S^2"
proof -
  have "S^2-W = 4*A*B" unfolding W_def S_def by (simp add: power2_eq_square algebra_simps)
  moreover have "0 \<le> 4*A*B" by (intro mult_nonneg_nonneg a0 b0; simp)
  ultimately show ?thesis by linarith
qed

lemma P_vertex: "4 * P x = (2*x-S)^2-delta"
  unfolding P_def delta_def W_def S_def by (simp add: power2_eq_square algebra_simps)

lemma Q_product: "Q x = ((x-A)^2+4*A)*((x-B)^2+4*B)"
  unfolding Q_def P_def W_def S_def by (simp add: power2_eq_square algebra_simps)

lemma Q_pos:
  assumes x: "1 \<le> x"
  shows "0 < Q x"
proof -
  have aux: "0 < (x-r)^2+4*r" if "0 \<le> r" for r
  proof (cases "r = 0")
    case True
    have "0 < x" using x by linarith
    then show ?thesis using True by simp
  next
    case False
    then show ?thesis using that zero_le_power2[of "x-r"] by linarith
  qed
  show ?thesis unfolding Q_product by (intro mult_pos_pos aux a0 b0)
qed

lemma N_deriv:
  "(N has_real_derivative -x*(3*(2*x-S)^2-delta)) (at x)"
  unfolding N_def P_def delta_def W_def S_def
  by (auto intro!: derivative_eq_intros simp: power2_eq_square algebra_simps)

lemma F_deriv:
  assumes xx: "1 \<le> x"
  shows "(F has_real_derivative N x / (Q x)^2) (at x)"
proof -
  have q: "(Q has_real_derivative 2*P x*(2*x-S)+4*W) (at x)"
    unfolding Q_def P_def S_def
    by (auto intro!: derivative_eq_intros simp: power2_eq_square algebra_simps)
  have nonzero: "Q x \<noteq> 0" using Q_pos[OF xx] by simp
  have ident: "Q x - x*(2*P x*(2*x-S)+4*W) = N x"
    unfolding Q_def N_def by (simp add: power2_eq_square algebra_simps)
  show ?thesis unfolding F_def
    by (auto intro!: derivative_eq_intros q simp: nonzero ident power2_eq_square)
qed

sublocale profile: ghu_profile F N "\<lambda>x. (Q x)^2"
proof
  show "(F has_real_derivative N x / (Q x)^2) (at x)" if "1 \<le> x" for x by (rule F_deriv[OF that])
  show "0 < (Q x)^2" if "1 \<le> x" for x by (intro zero_less_power Q_pos that)
  show "continuous_on {x..y} N" for x y unfolding N_def P_def by (intro continuous_intros)
qed

lemma N_step:
  assumes a: "1 \<le> x" and b: "x < y"
  obtains z where "x < z" "z < y" "N y-N x = (y-x)*(-z*(3*(2*z-S)^2-delta))"
  using MVT2[OF b, where f=N and f'="\<lambda>z. -z*(3*(2*z-S)^2-delta)"] N_deriv that by blast

lemma N_falls:
  assumes a: "1 \<le> x" and b: "x < y"
      and c: "\<And>z. x < z \<Longrightarrow> z < y \<Longrightarrow> delta < 3*(2*z-S)^2"
  shows "N y < N x"
proof -
  obtain z where z: "x < z" "z < y" "N y-N x = (y-x)*(-z*(3*(2*z-S)^2-delta))"
    by (rule N_step[OF a b])
  have "(y-x)*(-z*(3*(2*z-S)^2-delta)) < 0"
    by (rule mult_pos_neg[OF _ mult_neg_pos]) (use a b z c[OF z(1-2)] in linarith)+
  then show ?thesis using z(3) by linarith
qed

lemma N_rises:
  assumes a: "1 \<le> x" and b: "x < y"
      and c: "\<And>z. x < z \<Longrightarrow> z < y \<Longrightarrow> 3*(2*z-S)^2 < delta"
  shows "N x < N y"
proof -
  obtain z where z: "x < z" "z < y" "N y-N x = (y-x)*(-z*(3*(2*z-S)^2-delta))"
    by (rule N_step[OF a b])
  have "(y-x)*(-z*(3*(2*z-S)^2-delta)) > 0"
    by (rule mult_pos_pos[OF _ mult_neg_neg]) (use a b z c[OF z(1-2)] in linarith)+
  then show ?thesis using z(3) by linarith
qed

text \<open>If delta is nonpositive the derivative of N can vanish only at the
  centre. Splitting there gives strict decrease including delta=0.\<close>

lemma N_no_turn:
  assumes d: "delta \<le> 0" and a: "1 \<le> x" and b: "x < y"
  shows "N y < N x"
proof -
  have aux: "delta < 3*(2*z-S)^2" if "z \<noteq> S/2" for z
  proof -
    have "2*z-S \<noteq> 0" using that by linarith
    then have "0 < (2*z-S)^2" by simp
    then show ?thesis using d by linarith
  qed
  show ?thesis
  proof (cases "x < S/2 \<and> S/2 < y")
    case True
    have l: "N (S/2) < N x" by (rule N_falls[OF a]) (use True in \<open>auto intro!: aux; linarith\<close>)+
    have r: "N y < N (S/2)" by (rule N_falls) (use a True in \<open>auto intro!: aux; linarith\<close>)+
    show ?thesis using l r by linarith
  next
    case False
    show ?thesis by (rule N_falls[OF a b]) (use False in \<open>intro aux; linarith\<close>)
  qed
qed

lemma N_negative_witness: "N (S+2) < 0"
proof -
  have prod: "0 \<le> A*B" by (intro mult_nonneg_nonneg a0 b0)
  have bd: "4*A*B \<le> S^2" using W_bound zero_le_power2[of "B-A"]
    unfolding W_def S_def by (simp add: power2_eq_square algebra_simps; linarith)
  have ident: "P (S+2) = A*B+4*S+4" unfolding P_def S_def by (simp add: algebra_simps)
  have pos: "0 < P (S+2)" using S_pos prod ident by linarith
  have calc: "2*(S+2)*(2*(S+2)-S) = 2*S^2+12*S+16"
    by (simp add: algebra_simps power2_eq_square)
  have neg: "P (S+2)-2*(S+2)*(2*(S+2)-S) < 0"
    using ident S_pos bd zero_le_power2[of S] calc by linarith
  have "0 \<le> W" unfolding W_def by simp
  then show ?thesis unfolding N_def using mult_pos_neg[OF pos neg] by linarith
qed

lemma single_regime:
  assumes d: "delta \<le> 0"
  shows "\<exists>p. first_peak N p \<and> summit F 1 p \<and> peak_set F 1 p False"
proof -
  let ?t = "S+2"
  have t: "1 < ?t" using S_pos by linarith
  have tail: "N x < 0" if "?t < x" for x
    using N_no_turn[OF d less_imp_le[OF t] that] N_negative_witness by linarith
  have bound: "F x < F ?t" if "?t < x" for x
    by (rule profile.falling[OF less_imp_le[OF t] that]) (rule tail)
  have dec: "N y < N x" if "1 \<le> x" "x < y" "y \<le> ?t" for x y by (rule N_no_turn[OF d that(1-2)])
  obtain p where p: "1 \<le> p" "p < ?t" "first_peak N p" "summit F 1 p"
      "\<And>x. 1 < x \<Longrightarrow> x < p \<Longrightarrow> 0 < N x" "\<And>x. p < x \<Longrightarrow> x \<le> ?t \<Longrightarrow> N x < 0"
    by (rule profile.main_peak[OF t N_negative_witness dec bound]; blast)
  have "peak_set F 1 p False"
    by (rule profile.one_peak[OF p(4) p(2)]; auto intro: p(5) p(6) tail)
  then show ?thesis using p(3-4) by blast
qed

end
end
