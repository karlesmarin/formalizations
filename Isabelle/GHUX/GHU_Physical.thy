(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Transfers the rational profile to the Gram entry of two pairs with fixed
   positive widths and splittings. Classifies the SS maxima for D >= 0. *)
theory GHU_Physical
  imports GHU_Split
begin

text \<open>Continuous pullback of a local maximum. Order preservation is
  required only on the two domains, even at their left endpoints.\<close>

lemma peak_pullback:
  fixes X f g :: "real \<Rightarrow> real"
  assumes start: "l \<le> x" and domain: "\<And>y. l \<le> y \<Longrightarrow> m \<le> X y"
    and cont: "filterlim X (nhds (X x)) (nhds x)"
    and comp: "\<And>y. l \<le> y \<Longrightarrow> f (X y) \<le> f (X x) \<Longrightarrow> g y \<le> g x"
    and pk: "peak f m (X x)"
  shows "peak g l x"
proof -
  have ev: "\<forall>\<^sub>F z in nhds (X x). m \<le> z \<longrightarrow> f z \<le> f (X x)"
    using pk unfolding peak_neighbourhood by blast
  have "\<forall>\<^sub>F y in nhds x. l \<le> y \<longrightarrow> g y \<le> g x"
    using eventually_compose_filterlim[OF ev cont] by (rule eventually_mono) (blast intro: comp domain)
  then show ?thesis using start unfolding peak_neighbourhood by blast
qed

locale ghu_pairs =
  fixes Gj Gk Dj Dk :: real
  assumes gj: "0 < Gj" and gk: "0 < Gk" and dj: "0 < Dj" and dk: "0 < Dk"
begin

definition g :: real where "g = (Gj+Gk)/2"
definition a :: real where "a = (Dj-Dk)/2"
definition b :: real where "b = (Dj+Dk)/2"
definition u :: real where "u = Dj/g"
definition v :: real where "v = Dk/g"
definition K :: real where "K = Gj*Gk*(Gj^2+Dj^2)*(Gk^2+Dk^2)/g^6"
definition X :: "real \<Rightarrow> real" where "X D = 1+(D/g)^2"
definition Y :: "real \<Rightarrow> real" where "Y x = g*sqrt (x-1)"

lemma g_pos: "0 < g" unfolding g_def using gj gk by (simp add: field_simps; linarith)
lemma b_pos: "0 < b" unfolding b_def using dj dk by (simp add: field_simps; linarith)
lemma K_pos: "0 < K" unfolding K_def
  by (intro divide_pos_pos mult_pos_pos add_pos_pos zero_less_power gj gk dj dk g_pos)

sublocale profile: ghu_rational "(a/g)^2" "(b/g)^2"
proof
  show "0 \<le> (a/g)^2" "0 \<le> (b/g)^2" by simp_all
  have "0 < (b/g)^2" by (intro zero_less_power divide_pos_pos b_pos g_pos)
  then show "0 < (a/g)^2+(b/g)^2" using zero_le_power2[of "a/g"] by linarith
qed

lemma double_identity: "profile.delta-48 = (u^2-4)*(v^2-4)-64"
proof -
  have ag: "a/g = (u-v)/2" unfolding a_def u_def v_def by (simp add: divide_simps algebra_simps)
  have bg: "b/g = (u+v)/2" unfolding b_def u_def v_def by (simp add: divide_simps algebra_simps)
  show ?thesis unfolding profile.delta_def profile.W_def profile.S_def unfolding ag bg
    by (simp add: field_simps power2_eq_square algebra_simps)
qed

lemma X_dom: "1 \<le> X D" unfolding X_def by simp
lemma Y_dom: "1 \<le> x \<Longrightarrow> 0 \<le> Y x"
  unfolding Y_def by (intro mult_nonneg_nonneg; use g_pos in auto)
lemma XY: "1 \<le> x \<Longrightarrow> X (Y x) = x"
  unfolding X_def Y_def using g_pos by simp
lemma YX: "0 \<le> D \<Longrightarrow> Y (X D) = D"
  unfolding X_def Y_def using g_pos by (simp add: abs_divide)
lemma X_gt: "0 \<le> E \<Longrightarrow> E < D \<Longrightarrow> X E < X D"
proof -
  assume e: "0 \<le> E" "E < D"
  have "E/g < D/g" by (rule divide_strict_right_mono[OF e(2) g_pos])
  then have "(E/g)^2 < (D/g)^2" by (intro power_strict_mono divide_nonneg_pos e(1) g_pos; simp)
  then show ?thesis unfolding X_def by simp
qed
lemma X_cont: "filterlim X (nhds (X D)) (nhds D)"
  unfolding X_def by (intro tendsto_intros filterlim_ident) (use g_pos in simp)
lemma Y_cont: "filterlim Y (nhds (Y x)) (nhds x)"
  unfolding Y_def by (intro tendsto_intros filterlim_ident)


text \<open>Start from the two closed formulas in eq:gram-resonancia. The
  real variable D here is the signed mass difference. All expressions
  for squared modulus depend only on its absolute value.\<close>

definition gram :: "real \<Rightarrow> complex" where
  "gram D = Complex g D * of_real Dj * of_real Dk /
    (2 * ((Complex g D)^2 + (of_real a)^2) * ((Complex g D)^2 + (of_real b)^2))"

definition diag :: "real \<Rightarrow> real \<Rightarrow> real" where
  "diag w r = r^2/(2*w*(w^2+r^2))"

definition rho :: "real \<Rightarrow> real" where
  "rho D = cmod (gram D) / sqrt (diag Gj Dj * diag Gk Dk)"

lemma diag_pos:
  "0 < w \<Longrightarrow> 0 < r \<Longrightarrow> 0 < diag w r"
  unfolding diag_def by (intro divide_pos_pos mult_pos_pos add_pos_pos zero_less_power; simp)

lemma rho_nonneg: "0 \<le> rho D"
  unfolding rho_def
  by (intro divide_nonneg_nonneg norm_ge_zero; use diag_pos[OF gj dj] diag_pos[OF gk dk] in \<open>simp add: mult_pos_pos\<close>)

lemma cmod_s: "(cmod (Complex g D))^2 = g^2 * X D"
  unfolding X_def using g_pos by (simp add: cmod_power2 power_divide field_simps algebra_simps)

lemma cmod_factor:
  "(cmod ((Complex g D)^2 + (of_real r)^2))^2 =
    g^4 * ((X D-(r/g)^2)^2 + 4*(r/g)^2)"
proof -
  have gn: "g \<noteq> 0" using g_pos by simp
  have raw: "(cmod ((Complex g D)^2 + (of_real r)^2))^2 =
    (g*g - D*D + r*r)^2 + (g*D+D*g)^2"
    by (subst cmod_power2) (simp add: power2_eq_square)
  show ?thesis unfolding raw X_def using gn
    by (simp add: field_simps power_divide power2_eq_square power_numeral_reduce algebra_simps)
qed

lemma no_complex_pole:
  "(Complex g D)^2 + (of_real r)^2 \<noteq> (0::complex)"
proof -
  have f: "0 < (X D-(r/g)^2)^2 + 4*(r/g)^2"
  proof (cases "r = 0")
    case True
    have "0 < X D" using X_dom[of D] by linarith
    then show ?thesis using True by simp
  next
    case False
    have "0 < (r/g)^2" using False g_pos by simp
    then show ?thesis using zero_le_power2[of "X D-(r/g)^2"] by linarith
  qed
  have "0 < (cmod ((Complex g D)^2 + (of_real r)^2))^2"
    unfolding cmod_factor by (intro mult_pos_pos zero_less_power g_pos f)
  then show ?thesis by auto
qed

lemma gram_norm:
  "(cmod (gram D))^2 = X D*Dj^2*Dk^2/(4*g^6*profile.Q (X D))"
proof -
  have raw: "(cmod (gram D))^2 = (g^2*X D)*Dj^2*Dk^2/
    (4*(g^4*((X D-(a/g)^2)^2+4*(a/g)^2))*(g^4*((X D-(b/g)^2)^2+4*(b/g)^2)))"
    unfolding gram_def
    by (simp only: norm_divide norm_mult power_mult_distrib power_divide cmod_s cmod_factor;
        simp add: norm_of_real)
  have f: "4*(g^4*((X D-(a/g)^2)^2+4*(a/g)^2))*(g^4*((X D-(b/g)^2)^2+4*(b/g)^2)) =
      g^2*(4*g^6*profile.Q (X D))"
    unfolding profile.Q_product by (simp add: power_numeral_reduce power2_eq_square ac_simps)
  have gn: "g^2 \<noteq> 0" using g_pos by simp
  show ?thesis unfolding raw f
    by (simp only: mult.assoc mult_divide_mult_cancel_left[OF gn])
qed

lemma rational_overlap: "(rho D)^2 = K * profile.F (X D)"
proof -
  have ds: "0 < diag Gj Dj * diag Gk Dk" by (intro mult_pos_pos diag_pos gj gk dj dk)
  have de: "(sqrt (diag Gj Dj * diag Gk Dk))^2 = diag Gj Dj * diag Gk Dk" using ds by simp
  have d1: "Dj \<noteq> 0" and d2: "Dk \<noteq> 0" using dj dk by simp_all
  show ?thesis unfolding rho_def
    apply (subst power_divide)
    apply (subst de)
    apply (subst gram_norm)
    unfolding diag_def K_def profile.F_def
    using d1 d2 by (simp add: divide_simps; algebra)
qed

lemma rho_lt:
  "rho D < rho E \<longleftrightarrow> profile.F (X D) < profile.F (X E)"
proof -
  have pow: "rho D < rho E \<longleftrightarrow> (rho D)^2 < (rho E)^2"
  proof
    assume h: "rho D < rho E"
    show "(rho D)^2 < (rho E)^2" by (intro power_strict_mono h rho_nonneg; simp)
  next
    assume h: "(rho D)^2 < (rho E)^2"
    show "rho D < rho E"
    proof (rule ccontr)
      assume "\<not> rho D < rho E"
      then have "(rho E)^2 \<le> (rho D)^2" by (intro power_mono rho_nonneg; linarith)
      then show False using h by linarith
    qed
  qed
  show ?thesis using pow unfolding rational_overlap by (simp add: K_pos)
qed

lemma rho_abs_mass: "rho (abs D) = rho D"
proof -
  have x: "X (abs D) = X D" unfolding X_def by (simp add: power_divide)
  show ?thesis by (intro antisym; simp only: not_less[symmetric] rho_lt x; simp)
qed

lemma rho_le: "rho D \<le> rho E \<longleftrightarrow> profile.F (X D) \<le> profile.F (X E)"
  by (simp only: not_less[symmetric] rho_lt)

lemma rho_peak:
  assumes D: "0 \<le> D"
  shows "peak rho 0 D \<longleftrightarrow> peak profile.F 1 (X D)"
proof
  assume h: "peak rho 0 D"
  have pull: "peak rho 0 (Y (X D))" using h YX[OF D] by simp
  show "peak profile.F 1 (X D)"
    by (rule peak_pullback[OF X_dom _ Y_cont _ pull]) (simp_all add: Y_dom rho_le XY X_dom)
next
  assume h: "peak profile.F 1 (X D)"
  show "peak rho 0 D" by (rule peak_pullback[OF D _ X_cont _ h]) (simp_all add: X_dom rho_le)
qed

lemma X_eq:
  assumes x: "1 \<le> x"
  shows "X D = x \<and> 0 \<le> D \<longleftrightarrow> D = Y x"
  using x YX[of D] Y_dom[OF x] XY[OF x] by auto

lemma peak_translate:
  assumes x: "1 \<le> x"
  shows "peak profile.F 1 x \<longleftrightarrow> peak rho 0 (Y x)"
  using rho_peak[OF Y_dom[OF x]] XY[OF x] by simp

lemma summit_transfer:
  assumes s: "summit profile.F 1 p"
  shows "summit rho 0 (Y p)"
proof -
  have p: "1 \<le> p" using s unfolding summit_def by blast
  have "rho E < rho (Y p)" if e: "0 \<le> E" "E \<noteq> Y p" for E
  proof -
    have "X E \<noteq> p" using e X_eq[OF p, of E] by blast
    then have "profile.F (X E) < profile.F p" using s X_dom[of E] unfolding summit_def by blast
    then show ?thesis using XY[OF p] rho_lt[of E "Y p"] by simp
  qed
  then show ?thesis using Y_dom[OF p] unfolding summit_def by blast
qed

lemma all_peaks_transfer:
  assumes p: "1 \<le> p" and peaks: "peak_set profile.F 1 p double"
  shows "peak_set rho 0 (Y p) double"
proof (cases double)
  case False
  have ref: "peak profile.F 1 x \<longleftrightarrow> x = p" for x
    using peaks False unfolding peak_set_def by simp
  have "peak rho 0 D \<longleftrightarrow> D = Y p" for D
  proof (cases "0 \<le> D")
    case True
    show ?thesis using rho_peak[OF True] ref[of "X D"] X_eq[OF p, of D] True by blast
  next
    case False
    then show ?thesis unfolding peak_def using Y_dom[OF p] by auto
  qed
  then show ?thesis unfolding peak_set_def using False by simp
next
  case True
  obtain q where q: "p < q" "\<forall>x. peak profile.F 1 x \<longleftrightarrow> x = p \<or> x = q"
    using peaks True unfolding peak_set_def by auto
  have q1: "1 \<le> q" using p q(1) by linarith
  have pq: "Y p < Y q"
    unfolding Y_def by (intro mult_strict_left_mono g_pos real_sqrt_less_mono; use q(1) in linarith)
  have both: "peak rho 0 D \<longleftrightarrow> D = Y p \<or> D = Y q" for D
  proof (cases "0 \<le> D")
    case True
    show ?thesis using rho_peak[OF True] q(2)[rule_format, of "X D"] X_eq[OF p, of D] X_eq[OF q1, of D] True by blast
  next
    case False
    then show ?thesis unfolding peak_def using Y_dom[OF p] Y_dom[OF q1] by auto
  qed
  show ?thesis unfolding peak_set_def using True pq both by (simp only: if_True; blast)
qed

theorem overlap_classification:
  "\<exists>D. summit rho 0 D \<and> first_peak profile.N (X D) \<and>
       peak_set rho 0 D (64 < (u^2-4)*(v^2-4))"
proof -
  obtain p where p: "first_peak profile.N p" "summit profile.F 1 p"
    "peak_set profile.F 1 p (48 < profile.delta)"
    using profile.rational_classification by blast
  have p1: "1 \<le> p" using p(2) unfolding summit_def by blast
  have h: "(48 < profile.delta) = (64 < (u^2-4)*(v^2-4))"
    using double_identity by linarith
  have loc: "peak_set rho 0 (Y p) (64 < (u^2-4)*(v^2-4))"
    using all_peaks_transfer[OF p1 p(3)] h by simp
  have main: "first_peak profile.N (X (Y p))" using XY[OF p1] p(1) by simp
  show ?thesis using summit_transfer[OF p(2)] loc main by blast
qed

corollary overlap_unique: "\<exists>!D. summit rho 0 D"
  using overlap_classification summit_unique by blast

corollary overlap_aligned: "summit rho 0 0 \<longleftrightarrow> profile.N 1 \<le> 0"
proof -
  obtain D where s: "summit rho 0 D" and p: "first_peak profile.N (X D)"
    using overlap_classification by blast
  have Dom: "0 \<le> D" using s unfolding summit_def by blast
  have a: "summit rho 0 0 \<longleftrightarrow> D = 0" using s summit_unique[OF s] by blast
  have z: "D = 0 \<longleftrightarrow> X D = 1" unfolding X_def using g_pos by simp
  show ?thesis using a z first_peak_iff[OF p] by blast
qed

corollary overlap_first_root:
  assumes "summit rho 0 D" "0 < profile.N 1"
  shows "1 < X D \<and> profile.N (X D) = 0 \<and>
    (\<forall>x. 1 < x \<longrightarrow> profile.N x = 0 \<longrightarrow> X D \<le> x)"
proof -
  obtain E where e: "summit rho 0 E" "first_peak profile.N (X E)"
    using overlap_classification by blast
  have "D = E" by (rule summit_unique[OF assms(1) e(1)])
  then show ?thesis using first_peak_iff[OF e(2)] assms(2) by blast
qed

corollary overlap_two_peaks:
  "(\<exists>D E. peak rho 0 D \<and> peak rho 0 E \<and> D \<noteq> E) \<longleftrightarrow> 64 < (u^2-4)*(v^2-4)"
  using overlap_classification peak_set_two_iff by blast

end
end
