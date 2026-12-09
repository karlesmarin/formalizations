(*  Title:      UHG_Midpoints.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Following N. J. Wildberger, Universal Hyperbolic Geometry I (arXiv:0909.1377; Geom. Dedicata 163, 2013),
   II (KoG 14, 2010), III (KoG 15, 2011) and IV (KoG 16, 2012); thanks to the author for the theory.

   UHG I Theorem 54 (Midpoints), UHG IV Theorem 3 (Side midpoints) and Theorem 4 (Side sydpoints).

   A side a1a2 (a = a1, b = a2, non-null side: Q(a)Q(b) - (a.b)^2 /= 0) has a midpoint precisely when Q(a)Q(b) is a
   square, and a sydpoint (for a.b /= 0) precisely when -Q(a)Q(b) is a square.  For a.b /= 0 these are equivalent to
   "1 - q(a,b) is a square" and "q(a,b) - 1 is a square".  For a.b = 0 there is no sydpoint (the candidate point is
   null, so its quadrances are undefined).

   Midpoints and sydpoints are defined as in UHG IV (Definitions 1 and 3): a point m = [k a + l b] of the side with
   non-null m and q(a,m) = q(b,m), resp. q(a,m) = -q(b,m).
*)

theory UHG_Midpoints
  imports UHG_Base.UHG_Base
begin

definition has_midpoint :: "'a::field v3 \<Rightarrow> 'a v3 \<Rightarrow> bool" where
  "has_midpoint a b \<longleftrightarrow>
     (\<exists>k l. (k \<noteq> 0 \<or> l \<noteq> 0) \<and> Qd (lin k a l b) \<noteq> 0 \<and>
            quad a (lin k a l b) = quad b (lin k a l b))"

definition has_sydpoint :: "'a::field v3 \<Rightarrow> 'a v3 \<Rightarrow> bool" where
  "has_sydpoint a b \<longleftrightarrow>
     (\<exists>k l. (k \<noteq> 0 \<or> l \<noteq> 0) \<and> Qd (lin k a l b) \<noteq> 0 \<and>
            quad a (lin k a l b) = - quad b (lin k a l b))"

subsection \<open>Algebraic core\<close>

lemma mid_gram:
  fixes P R c k l :: "'a::comm_ring_1"
  shows "R * (k*P + l*c)^2 - P * (k*c + l*R)^2 = (P*R - c^2) * (k^2*P - l^2*R)"
  by (simp add: algebra_simps power2_eq_square)

lemma syd_gram:
  fixes P R c k l :: "'a::comm_ring_1"
  shows "R * (k*P + l*c)^2 + P * (k*c + l*R)^2 - 2 * (P*R) * (k^2*P + 2*k*l*c + l^2*R)
         = - (P*R - c^2) * (k^2*P + l^2*R)"
  by (simp add: algebra_simps power2_eq_square)

lemma frac_eq_iff:
  fixes X Y P R Q :: "'a::field"
  assumes "P \<noteq> 0" "R \<noteq> 0" "Q \<noteq> 0"
  shows "(X/(P*Q) = Y/(R*Q)) = (R*X = P*Y)"
proof -
  have k: "X*(R*Q) - Y*(P*Q) = (R*X - P*Y)*Q" by (simp add: algebra_simps)
  have s1: "(X/(P*Q) = Y/(R*Q)) = (X*(R*Q) = Y*(P*Q))" using assms by (simp add: field_simps)
  have s2: "(X*(R*Q) = Y*(P*Q)) = (X*(R*Q) - Y*(P*Q) = 0)" by (simp only: right_minus_eq)
  have s3: "(X*(R*Q) - Y*(P*Q) = 0) = (R*X = P*Y)" using assms(3) by (simp add: k mult_eq_0_iff)
  show ?thesis using s1 s2 s3 by blast
qed

lemma frac_sum_iff:
  fixes X Y P R Q :: "'a::field"
  assumes "P \<noteq> 0" "R \<noteq> 0" "Q \<noteq> 0"
  shows "(X/(P*Q) + Y/(R*Q) = 2) = (R*X + P*Y = 2*(P*R*Q))"
proof -
  have nz: "P*R*Q \<noteq> 0" using assms by simp
  have m1: "X/(P*Q) * (P*R*Q) = R*X" using assms by (simp add: field_simps)
  have m2: "Y/(R*Q) * (P*R*Q) = P*Y" using assms by (simp add: field_simps)
  have d: "(X/(P*Q) + Y/(R*Q)) * (P*R*Q) = R*X + P*Y" by (simp only: distrib_right m1 m2)
  have "(X/(P*Q) + Y/(R*Q) = 2) = ((X/(P*Q) + Y/(R*Q)) * (P*R*Q) = 2 * (P*R*Q))"
    using nz by simp
  also have "\<dots> = (R*X + P*Y = 2*(P*R*Q))" by (simp only: d)
  finally show ?thesis .
qed

text \<open>Quadrances from a point of the side, in Gram notation P = Q(a), R = Q(b), c = a.b.\<close>

lemma dots:
  "dot a (lin k a l b) = k * Qd a + l * dot a b"
  "dot b (lin k a l b) = k * dot a b + l * Qd b"
  by (simp_all add: dot_lin Qd_def dot_comm[of b a])

lemma mid_cond:
  assumes "Qd a \<noteq> 0" "Qd b \<noteq> 0" "Qd (lin k a l b) \<noteq> 0"
  shows "quad a (lin k a l b) = quad b (lin k a l b)
         \<longleftrightarrow> Qd b * (k*Qd a + l*dot a b)^2 = Qd a * (k*dot a b + l*Qd b)^2"
  using assms by (simp add: quad_def dots frac_eq_iff)

lemma syd_cond:
  assumes "Qd a \<noteq> 0" "Qd b \<noteq> 0" "Qd (lin k a l b) \<noteq> 0"
  shows "quad a (lin k a l b) = - quad b (lin k a l b)
         \<longleftrightarrow> Qd b * (k*Qd a + l*dot a b)^2 + Qd a * (k*dot a b + l*Qd b)^2
             = 2 * (Qd a * Qd b * Qd (lin k a l b))"
proof -
  have "quad a (lin k a l b) = - quad b (lin k a l b) \<longleftrightarrow>
        (dot a (lin k a l b))^2/(Qd a * Qd (lin k a l b))
        + (dot b (lin k a l b))^2/(Qd b * Qd (lin k a l b)) = 2"
    apply (simp add: quad_def)
    apply (metis diff_eq_eq add.commute)
    done
  also have "\<dots> \<longleftrightarrow> Qd b * (k*Qd a + l*dot a b)^2 + Qd a * (k*dot a b + l*Qd b)^2
             = 2 * (Qd a * Qd b * Qd (lin k a l b))"
    using assms by (simp add: dots frac_sum_iff)
  finally show ?thesis .
qed

subsection \<open>Midpoints (UHG I Th. 54, UHG IV Th. 3)\<close>

theorem midpoint_iff_square:
  fixes a b :: "'a::field v3"
  assumes hP: "Qd a \<noteq> 0" and hR: "Qd b \<noteq> 0"
    and hD: "Qd a * Qd b - (dot a b)^2 \<noteq> 0" and h2: "(2::'a) \<noteq> 0"
  shows "has_midpoint a b \<longleftrightarrow> (\<exists>s. Qd a * Qd b = s^2)"
proof
  assume "has_midpoint a b"
  then obtain k l where kl: "k \<noteq> 0 \<or> l \<noteq> 0" and Qm: "Qd (lin k a l b) \<noteq> 0"
    and eq: "quad a (lin k a l b) = quad b (lin k a l b)"
    unfolding has_midpoint_def by blast
  have e1: "Qd b * (k*Qd a + l*dot a b)^2 = Qd a * (k*dot a b + l*Qd b)^2"
    using mid_cond[OF hP hR Qm] eq by simp
  have "(Qd a * Qd b - (dot a b)^2) * (k^2 * Qd a - l^2 * Qd b) = 0"
    using e1 mid_gram[of "Qd b" "k" "Qd a" "l" "dot a b"] by simp
  with hD have e2: "k^2 * Qd a = l^2 * Qd b" by simp
  have k0: "k \<noteq> 0"
  proof
    assume "k = 0"
    with e2 hR have "l = 0" by simp
    with \<open>k = 0\<close> kl show False by simp
  qed
  have l0: "l \<noteq> 0"
  proof
    assume "l = 0"
    with e2 hP have "k = 0" by simp
    with \<open>l = 0\<close> kl show False by simp
  qed
  have "(k * Qd a / l)^2 = Qd a * Qd b"
  proof -
    have "(k * Qd a / l)^2 = (k^2 * Qd a) * Qd a / l^2"
      by (simp add: power_divide power2_eq_square field_simps)
    also have "\<dots> = (l^2 * Qd b) * Qd a / l^2" using e2 by simp
    also have "\<dots> = Qd a * Qd b" using l0 by simp
    finally show ?thesis .
  qed
  then show "\<exists>s. Qd a * Qd b = s^2" by metis
next
  assume "\<exists>s. Qd a * Qd b = s^2"
  then obtain s where s2: "Qd a * Qd b = s^2" by blast
  have s0: "s \<noteq> 0" using s2 hP hR by auto
  obtain l where l2: "l^2 = s^2" and l0: "l \<noteq> 0" and lc: "l + dot a b \<noteq> 0"
  proof (cases "s + dot a b = 0")
    case True
    have "-s + dot a b \<noteq> 0"
    proof
      assume h: "-s + dot a b = 0"
      have "2 * s = (s + dot a b) - (-s + dot a b)" by (simp add: algebra_simps)
      then have "2 * s = 0" using True h by simp
      with h2 s0 show False by simp
    qed
    then show ?thesis using that[of "-s"] s0 by simp
  next
    case False
    then show ?thesis using that[of s] s0 by simp
  qed
  define k where "k = Qd b"
  have k0: "k \<noteq> 0" using hR by (simp add: k_def)
  have Qm: "Qd (lin k a l b) = 2 * Qd b * l * (l + dot a b)"
  proof -
    have "Qd (lin k a l b) = k^2 * Qd a + 2 * k * l * dot a b + l^2 * Qd b" by (rule Qd_lin)
    also have "\<dots> = 2 * Qd b * (Qd a * Qd b) + 2 * Qd b * l * dot a b" using l2 s2
      by (simp add: k_def algebra_simps power2_eq_square)
    also have "\<dots> = 2 * Qd b * l * (l + dot a b)" using l2 s2
      by (simp add: algebra_simps power2_eq_square)
    finally show ?thesis .
  qed
  have Qm0: "Qd (lin k a l b) \<noteq> 0" using Qm h2 hR l0 lc by simp
  have "k^2 * Qd a - l^2 * Qd b = 0" using l2 s2 by (simp add: k_def power2_eq_square algebra_simps)
  then have "Qd b * (k*Qd a + l*dot a b)^2 = Qd a * (k*dot a b + l*Qd b)^2"
    using mid_gram[of "Qd b" "k" "Qd a" "l" "dot a b"] by simp
  with mid_cond[OF hP hR Qm0] k0 show "has_midpoint a b"
    unfolding has_midpoint_def using Qm0 k0 by blast
qed

theorem midpoint_iff_one_minus_q_square:
  fixes a b :: "'a::field v3"
  assumes "Qd a \<noteq> 0" "Qd b \<noteq> 0" "Qd a * Qd b - (dot a b)^2 \<noteq> 0" "(2::'a) \<noteq> 0"
    and "dot a b \<noteq> 0"
  shows "has_midpoint a b \<longleftrightarrow> (\<exists>t. 1 - quad a b = t^2)"
proof -
  have e: "1 - quad a b = (dot a b)^2 / (Qd a * Qd b)" by (simp add: quad_def)
  show ?thesis
    unfolding midpoint_iff_square[OF assms(1-4)] e
  proof
    assume "\<exists>s. Qd a * Qd b = s^2"
    then obtain s where s: "Qd a * Qd b = s^2" by blast
    have "s \<noteq> 0" using s assms(1,2) by auto
    then have "(dot a b)^2/(Qd a * Qd b) = (dot a b / s)^2"
      using s by (simp add: power_divide)
    then show "\<exists>t. (dot a b)^2 / (Qd a * Qd b) = t^2" by blast
  next
    assume "\<exists>t. (dot a b)^2 / (Qd a * Qd b) = t^2"
    then obtain t where t: "(dot a b)^2 / (Qd a * Qd b) = t^2" by blast
    have t0: "t \<noteq> 0" using t assms(1,2,5) by auto
    have "Qd a * Qd b = (dot a b / t)^2"
      using t t0 assms(1,2) by (simp add: power_divide field_simps)
    then show "\<exists>s. Qd a * Qd b = s^2" by blast
  qed
qed

subsection \<open>Sydpoints (UHG IV Th. 4)\<close>

theorem sydpoint_iff_square:
  fixes a b :: "'a::field v3"
  assumes hP: "Qd a \<noteq> 0" and hR: "Qd b \<noteq> 0"
    and hD: "Qd a * Qd b - (dot a b)^2 \<noteq> 0" and h2: "(2::'a) \<noteq> 0" and hc: "dot a b \<noteq> 0"
  shows "has_sydpoint a b \<longleftrightarrow> (\<exists>s. - (Qd a * Qd b) = s^2)"
proof
  assume "has_sydpoint a b"
  then obtain k l where kl: "k \<noteq> 0 \<or> l \<noteq> 0" and Qm: "Qd (lin k a l b) \<noteq> 0"
    and eq: "quad a (lin k a l b) = - quad b (lin k a l b)"
    unfolding has_sydpoint_def by blast
  have e1: "Qd b * (k*Qd a + l*dot a b)^2 + Qd a * (k*dot a b + l*Qd b)^2
            = 2 * (Qd a * Qd b * Qd (lin k a l b))"
    using syd_cond[OF hP hR Qm] eq by simp
  have "- (Qd a * Qd b - (dot a b)^2) * (k^2 * Qd a + l^2 * Qd b) = 0"
    using e1 syd_gram[of "Qd b" "k" "Qd a" "l" "dot a b"] by (simp add: Qd_lin)
  with hD have e2: "k^2 * Qd a = - (l^2 * Qd b)" by (simp add: add_eq_0_iff)
  have k0: "k \<noteq> 0"
  proof
    assume "k = 0"
    with e2 hR have "l = 0" by simp
    with \<open>k = 0\<close> kl show False by simp
  qed
  have l0: "l \<noteq> 0"
  proof
    assume "l = 0"
    with e2 hP have "k = 0" by simp
    with \<open>l = 0\<close> kl show False by simp
  qed
  have "(k * Qd a / l)^2 = - (Qd a * Qd b)"
  proof -
    have "(k * Qd a / l)^2 = (k^2 * Qd a) * Qd a / l^2"
      by (simp add: power_divide power2_eq_square field_simps)
    also have "\<dots> = - (l^2 * Qd b) * Qd a / l^2" using e2 by simp
    also have "\<dots> = - (Qd a * Qd b)" using l0 by simp
    finally show ?thesis .
  qed
  then show "\<exists>s. - (Qd a * Qd b) = s^2" by metis
next
  assume "\<exists>s. - (Qd a * Qd b) = s^2"
  then obtain s where s2: "- (Qd a * Qd b) = s^2" by blast
  have s0: "s \<noteq> 0" using s2 hP hR by auto
  define k where "k = Qd b"
  have k0: "k \<noteq> 0" using hR by (simp add: k_def)
  have s2': "Qd a * Qd b + s^2 = 0" using s2 by (simp add: neg_eq_iff_add_eq_0)
  have e2: "k^2 * Qd a + s^2 * Qd b = 0"
  proof -
    have "k^2 * Qd a + s^2 * Qd b = Qd b * (Qd a * Qd b + s^2)"
      by (simp add: k_def power2_eq_square algebra_simps)
    then show ?thesis using s2' by simp
  qed
  have Qm: "Qd (lin k a s b) = 2 * k * s * dot a b"
    using Qd_lin[of k a s b] e2 by simp
  have Qm0: "Qd (lin k a s b) \<noteq> 0" using Qm h2 k0 s0 hc by simp
  have g1: "Qd b * (k*Qd a + s*dot a b)^2 + Qd a * (k*dot a b + s*Qd b)^2
             - 2 * (Qd a * Qd b) * (k^2 * Qd a + 2*k*s*dot a b + s^2 * Qd b) = 0"
    by (subst syd_gram[of "Qd b" k "Qd a" s "dot a b"]) (simp add: e2)
  have "Qd b * (k*Qd a + s*dot a b)^2 + Qd a * (k*dot a b + s*Qd b)^2
        = 2 * (Qd a * Qd b * Qd (lin k a s b))"
    using g1 by (simp only: Qd_lin right_minus_eq mult.assoc)
  with syd_cond[OF hP hR Qm0] k0 show "has_sydpoint a b"
    unfolding has_sydpoint_def using Qm0 k0 by blast
qed

theorem sydpoint_iff_q_minus_one_square:
  fixes a b :: "'a::field v3"
  assumes "Qd a \<noteq> 0" "Qd b \<noteq> 0" "Qd a * Qd b - (dot a b)^2 \<noteq> 0" "(2::'a) \<noteq> 0" "dot a b \<noteq> 0"
  shows "has_sydpoint a b \<longleftrightarrow> (\<exists>t. quad a b - 1 = t^2)"
proof -
  have e: "quad a b - 1 = - ((dot a b)^2 / (Qd a * Qd b))" by (simp add: quad_def)
  show ?thesis
    unfolding sydpoint_iff_square[OF assms] e
  proof
    assume "\<exists>s. - (Qd a * Qd b) = s^2"
    then obtain s where s: "- (Qd a * Qd b) = s^2" by blast
    have s': "s^2 = - (Qd a * Qd b)" using s by simp
    have "(dot a b / s)^2 = - ((dot a b)^2 / (Qd a * Qd b))"
      by (simp add: power_divide s' divide_minus_right)
    then show "\<exists>t. - ((dot a b)^2 / (Qd a * Qd b)) = t^2" by metis
  next
    assume "\<exists>t. - ((dot a b)^2 / (Qd a * Qd b)) = t^2"
    then obtain t where t: "- ((dot a b)^2 / (Qd a * Qd b)) = t^2" by blast
    have t0: "t \<noteq> 0" using t assms(1,2,5) by auto
    have "(dot a b / t)^2 = (dot a b)^2 / (- ((dot a b)^2 / (Qd a * Qd b)))"
      by (simp add: power_divide t)
    also have "\<dots> = - (Qd a * Qd b)" using assms(1,2,5) by (simp add: field_simps)
    finally have "- (Qd a * Qd b) = (dot a b / t)^2" by simp
    then show "\<exists>s. - (Qd a * Qd b) = s^2" by blast
  qed
qed

text \<open>When a . b = 0 there is no sydpoint at all (the point would be null).\<close>

theorem no_sydpoint_perpendicular:
  fixes a b :: "'a::field v3"
  assumes hP: "Qd a \<noteq> 0" and hR: "Qd b \<noteq> 0"
    and hD: "Qd a * Qd b - (dot a b)^2 \<noteq> 0" and hc: "dot a b = 0"
  shows "\<not> has_sydpoint a b"
proof
  assume "has_sydpoint a b"
  then obtain k l where kl: "k \<noteq> 0 \<or> l \<noteq> 0" and Qm: "Qd (lin k a l b) \<noteq> 0"
    and eq: "quad a (lin k a l b) = - quad b (lin k a l b)"
    unfolding has_sydpoint_def by blast
  have e1: "Qd b * (k*Qd a + l*dot a b)^2 + Qd a * (k*dot a b + l*Qd b)^2
            = 2 * (Qd a * Qd b * Qd (lin k a l b))"
    using syd_cond[OF hP hR Qm] eq by simp
  have "- (Qd a * Qd b - (dot a b)^2) * (k^2 * Qd a + l^2 * Qd b) = 0"
    using e1 syd_gram[of "Qd b" "k" "Qd a" "l" "dot a b"] by (simp add: Qd_lin)
  with hD have "k^2 * Qd a + l^2 * Qd b = 0" by simp
  then have "Qd (lin k a l b) = 0" using hc by (simp add: Qd_lin)
  with Qm show False by simp
qed

thm_oracles midpoint_iff_square midpoint_iff_one_minus_q_square sydpoint_iff_square sydpoint_iff_q_minus_one_square no_sydpoint_perpendicular

end
