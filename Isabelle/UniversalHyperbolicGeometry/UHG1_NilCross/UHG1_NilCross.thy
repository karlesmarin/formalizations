(*  Title:      UHG1_NilCross.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Following N. J. Wildberger, Universal Hyperbolic Geometry I (arXiv:0909.1377; Geom. Dedicata 163, 2013),
   II (KoG 14, 2010), III (KoG 15, 2011) and IV (KoG 16, 2012); thanks to the author for the theory.

   UHG I, Theorem 80 (Nil cross law).  For a singly nil triangle a1 a2 a3 (a3 null) with S1 = S(a1a2, a1a3),
   S2 = S(a1a2, a2a3) and q3 = q(a1,a2):
        q3^2 - 2 q3 (1/S1 + 1/S2 - 2/(S1 S2)) + (1/S1 - 1/S2)^2 = 0,
   equivalently S1^2 S2^2 q3^2 - 2 q3 S1 S2 (S1+S2-2) + (S2-S1)^2 = 0.  Consequently
   (q3 - (1/S1 + 1/S2 - 2/(S1 S2)))^2 = 4 (1-S1)(1-S2)/(S1 S2)^2, so (1-S1)(1-S2) is a square (2 /= 0).
*)

theory UHG1_NilCross
  imports UHG_Base.UHG_Base
begin

lemma gram_nil_cross:
  fixes A B p r s S1 S2 :: "'a::field"
  assumes A: "A \<noteq> 0" and B: "B \<noteq> 0" and D: "A * B - p^2 \<noteq> 0" and r: "r \<noteq> 0" and s: "s \<noteq> 0"
    and S1: "S1 = 1 + (A*s - r*p)^2 / ((A*B - p^2) * r^2)" and S1n: "S1 \<noteq> 0"
    and S2: "S2 = 1 + (p*s - r*B)^2 / ((A*B - p^2) * s^2)" and S2n: "S2 \<noteq> 0"
  shows "(1 - p^2/(A*B))^2
           - 2 * (1 - p^2/(A*B)) * (1/S1 + 1/S2 - 2/(S1*S2)) + (1/S1 - 1/S2)^2 = 0"
proof -
  obtain D' where hD: "D' = A*B - p^2" by blast
  obtain N1 where hN1: "N1 = D'*r^2 + (A*s - r*p)^2" by blast
  obtain N2 where hN2: "N2 = D'*s^2 + (p*s - r*B)^2" by blast
  have D0: "D' \<noteq> 0" using D hD by metis
  have S1': "S1 = N1 / (D' * r^2)"
    using D0 r by (simp add: S1 hD[symmetric] hN1 field_simps)
  have S2': "S2 = N2 / (D' * s^2)"
    using D0 s by (simp add: S2 hD[symmetric] hN2 field_simps)
  have N1ne: "N1 \<noteq> 0" using S1n S1' by auto
  have N2ne: "N2 \<noteq> 0" using S2n S2' by auto
  show ?thesis
    unfolding S1' S2'
    using A B D0 r s N1ne N2ne
    apply (simp add: field_simps)
    apply (simp add: hD hN1 hN2 algebra_simps power2_eq_square)
    done
qed

theorem nil_cross_law:
  fixes a1 a2 a3 :: "'a::field v3"
  assumes "Qd a1 \<noteq> 0" "Qd a2 \<noteq> 0" "Qd a3 = 0"
    and "Qd (cross a1 a2) \<noteq> 0" "Qd (cross a1 a3) \<noteq> 0" "Qd (cross a2 a3) \<noteq> 0"
    and "spread (cross a1 a2) (cross a1 a3) \<noteq> 0" "spread (cross a1 a2) (cross a2 a3) \<noteq> 0"
  defines "S1 \<equiv> spread (cross a1 a2) (cross a1 a3)"
    and "S2 \<equiv> spread (cross a1 a2) (cross a2 a3)"
    and "q3 \<equiv> quad a1 a2"
  shows "q3^2 - 2 * q3 * (1/S1 + 1/S2 - 2/(S1*S2)) + (1/S1 - 1/S2)^2 = 0"
proof -
  define A where "A = Qd a1"
  define B where "B = Qd a2"
  define p where "p = dot a1 a2"
  define r where "r = dot a1 a3"
  define s where "s = dot a2 a3"
  have Q12: "Qd (cross a1 a2) = - (A*B - p^2)" by (simp add: Qd_cross A_def B_def p_def)
  have Q13: "Qd (cross a1 a3) = r^2"
    using assms(3) by (simp add: Qd_cross r_def A_def)
  have Q23: "Qd (cross a2 a3) = s^2"
    using assms(3) by (simp add: Qd_cross s_def B_def)
  have d12_13: "dot (cross a1 a2) (cross a1 a3) = - (A*s - r*p)"
    by (simp add: dot_cross A_def s_def r_def p_def dot_comm[of a2 a1] Qd_def)
  have d12_23: "dot (cross a1 a2) (cross a2 a3) = - (p*s - r*B)"
    by (simp add: dot_cross dot_comm[of a2 a1] B_def s_def r_def p_def Qd_def)
  have hD: "A*B - p^2 \<noteq> 0" using assms(4) Q12 by simp
  have hr: "r \<noteq> 0" using assms(5) Q13 by simp
  have hs: "s \<noteq> 0" using assms(6) Q23 by simp
  have S1e: "S1 = 1 + (A*s - r*p)^2 / ((A*B - p^2) * r^2)"
  proof -
    have "S1 = 1 - (- (A*s - r*p))^2 / ((- (A*B - p^2)) * r^2)"
      by (simp only: S1_def spread_def d12_13 Q12 Q13)
    also have "\<dots> = 1 + (A*s - r*p)^2 / ((A*B - p^2) * r^2)"
      by (simp only: power2_minus mult_minus_left divide_minus_right diff_minus_eq_add)
    finally show ?thesis .
  qed
  have S2e: "S2 = 1 + (p*s - r*B)^2 / ((A*B - p^2) * s^2)"
  proof -
    have "S2 = 1 - (- (p*s - r*B))^2 / ((- (A*B - p^2)) * s^2)"
      by (simp only: S2_def spread_def d12_23 Q12 Q23)
    also have "\<dots> = 1 + (p*s - r*B)^2 / ((A*B - p^2) * s^2)"
      by (simp only: power2_minus mult_minus_left divide_minus_right diff_minus_eq_add)
    finally show ?thesis .
  qed
  have q3e: "q3 = 1 - p^2/(A*B)"
    by (simp add: q3_def quad_def A_def B_def p_def)
  show ?thesis
    unfolding q3e
    apply (rule gram_nil_cross)
    using assms hD hr hs S1e S2e unfolding A_def B_def S1_def S2_def by auto
qed

theorem nil_cross_square:
  fixes q3 S1 S2 :: "'a::field"
  assumes "S1 \<noteq> 0" "S2 \<noteq> 0"
    and "q3^2 - 2 * q3 * (1/S1 + 1/S2 - 2/(S1*S2)) + (1/S1 - 1/S2)^2 = 0"
  shows "(q3 - (1/S1 + 1/S2 - 2/(S1*S2)))^2 = 4 * (1 - S1) * (1 - S2) / (S1^2 * S2^2)"
proof -
  have "(q3 - (1/S1 + 1/S2 - 2/(S1*S2)))^2
      = (q3^2 - 2 * q3 * (1/S1 + 1/S2 - 2/(S1*S2)) + (1/S1 - 1/S2)^2)
        + ((1/S1 + 1/S2 - 2/(S1*S2))^2 - (1/S1 - 1/S2)^2)"
    by (simp add: algebra_simps power2_eq_square)
  also have "\<dots> = 4 * (1 - S1) * (1 - S2) / (S1^2 * S2^2)"
    using assms(1,2) assms(3) by (simp add: field_simps power2_eq_square)
  finally show ?thesis .
qed

lemma four_ne_zero_fld:
  assumes "(2::'a::idom) \<noteq> 0"
  shows "(4::'a) \<noteq> 0"
proof -
  have e: "(2::'a) * 2 = 4" by simp
  have "(2::'a) * 2 \<noteq> 0" by (metis assms mult_eq_0_iff)
  thus ?thesis by (metis e)
qed

lemma sq_half:
  fixes v P :: "'a::field"
  assumes two: "(2::'a) \<noteq> 0" and h: "v^2 = 4 * P"
  shows "(v / 2)^2 = P"
proof -
  have f: "(4::'a) \<noteq> 0" by (rule four_ne_zero_fld[OF two])
  have e: "(2::'a) * 2 = 4" by simp
  have "(v/2)^2 = v*v/(2*2)" by (simp add: power2_eq_square)
  also have "\<dots> = v^2/4" by (simp only: e power2_eq_square)
  also have "\<dots> = P" using h f by (simp add: nonzero_mult_div_cancel_left)
  finally show ?thesis .
qed

lemma sq_exists:
  fixes S1 S2 u :: "'a::field"
  assumes two: "(2::'a) \<noteq> 0" and "S1 \<noteq> 0" "S2 \<noteq> 0"
    and h: "u^2 = 4 * (1 - S1) * (1 - S2) / (S1^2 * S2^2)"
  shows "\<exists>t. (1 - S1) * (1 - S2) = t^2"
proof -
  have S: "S1^2 * S2^2 \<noteq> 0" using assms(2,3) by simp
  have "(S1 * S2 * u)^2 = (S1^2 * S2^2) * u^2" by (simp add: power_mult_distrib)
  also have "\<dots> = 4 * ((1 - S1) * (1 - S2))" using h S by simp
  finally have "(S1 * S2 * u)^2 = 4 * ((1 - S1) * (1 - S2))" .
  from sq_half[OF two this] show ?thesis by metis
qed

theorem nil_cross_square_exists:
  fixes q3 S1 S2 :: "'a::field"
  assumes two: "(2::'a) \<noteq> 0" and "S1 \<noteq> 0" "S2 \<noteq> 0"
    and "q3^2 - 2 * q3 * (1/S1 + 1/S2 - 2/(S1*S2)) + (1/S1 - 1/S2)^2 = 0"
  shows "\<exists>t. (1 - S1) * (1 - S2) = t^2"
  using sq_exists[OF two assms(2,3) nil_cross_square[OF assms(2,3,4)]] .

theorem nil_cross_square_exists_triangle:
  fixes a1 a2 a3 :: "'a::field v3"
  assumes two: "(2::'a) \<noteq> 0"
    and "Qd a1 \<noteq> 0" "Qd a2 \<noteq> 0" "Qd a3 = 0"
    and "Qd (cross a1 a2) \<noteq> 0" "Qd (cross a1 a3) \<noteq> 0" "Qd (cross a2 a3) \<noteq> 0"
    and "spread (cross a1 a2) (cross a1 a3) \<noteq> 0" "spread (cross a1 a2) (cross a2 a3) \<noteq> 0"
  shows "\<exists>t. (1 - spread (cross a1 a2) (cross a1 a3)) * (1 - spread (cross a1 a2) (cross a2 a3)) = t^2"
proof -
  have L: "quad a1 a2^2 - 2 * quad a1 a2 * (1/spread (cross a1 a2) (cross a1 a3) + 1/spread (cross a1 a2) (cross a2 a3)
      - 2/(spread (cross a1 a2) (cross a1 a3) * spread (cross a1 a2) (cross a2 a3)))
      + (1/spread (cross a1 a2) (cross a1 a3) - 1/spread (cross a1 a2) (cross a2 a3))^2 = 0"
    using nil_cross_law[OF assms(2-)] by simp
  show ?thesis
    by (rule nil_cross_square_exists[OF two assms(8,9) L])
qed

theorem nil_cross_third_spread_zero:
  fixes a1 a2 a3 :: "'a::field v3"
  assumes "Qd a3 = 0" "Qd (cross a1 a3) \<noteq> 0" "Qd (cross a2 a3) \<noteq> 0"
  shows "spread (cross a1 a3) (cross a2 a3) = 0"
proof -
  have Q1: "Qd (cross a1 a3) = (dot a1 a3)^2"
    using assms(1) by (simp add: Qd_cross)
  have Q2: "Qd (cross a2 a3) = (dot a2 a3)^2"
    using assms(1) by (simp add: Qd_cross)
  have D: "dot (cross a1 a3) (cross a2 a3) = dot a1 a3 * dot a2 a3"
    using assms(1) by (simp add: dot_cross dot_comm[of a3 a2] Qd_def)
  have r: "dot a1 a3 \<noteq> 0" using assms(2) Q1 by simp
  have s: "dot a2 a3 \<noteq> 0" using assms(3) Q2 by simp
  show ?thesis
    using r s by (simp add: spread_def D Q1 Q2 power_mult_distrib)
qed

thm_oracles nil_cross_law nil_cross_square nil_cross_square_exists nil_cross_square_exists_triangle nil_cross_third_spread_zero

end
