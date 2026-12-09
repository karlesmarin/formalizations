(*  Title:      UHG1_PythagorasMid.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Following N. J. Wildberger, Universal Hyperbolic Geometry I (arXiv:0909.1377; Geom. Dedicata 163, 2013),
   II (KoG 14, 2010), III (KoG 15, 2011) and IV (KoG 16, 2012); thanks to the author for the theory.

   UHG I, Theorem 57 (Pythagoras mid).  With q_i = 4 p_i (1 - p_i) and 2 /= 0 (an integral domain in which 2 is not
   zero):  q3 = q1 + q2 - q1 q2  precisely when  p3 = p1 + p2 - 2 p1 p2  or  p3 = 2 p1 p2 - p1 - p2 + 1.
   The identity behind it has the factor p3 - p1 - p2 + 2 p1 p2.
*)

theory UHG1_PythagorasMid
  imports Complex_Main
begin

theorem pythagoras_mid_identity:
  fixes p1 p2 p3 :: "'a::comm_ring_1"
  shows "4*p3*(1-p3) - 4*p1*(1-p1) - 4*p2*(1-p2) + (4*p1*(1-p1)) * (4*p2*(1-p2))
         = -4 * (p3 - p1 - p2 + 2*p1*p2) * (p3 - 2*p1*p2 + p1 + p2 - 1)"
  by (simp add: algebra_simps power2_eq_square)

lemma four_ne_zero_idom:
  assumes "(2::'a::idom) \<noteq> 0"
  shows "(4::'a) \<noteq> 0"
proof -
  have e: "(2::'a) * 2 = 4" by simp
  have "(2::'a) * 2 \<noteq> 0" by (metis assms mult_eq_0_iff)
  thus ?thesis by (metis e)
qed

lemma pythagoras_mid_aux:
  fixes p1 p2 p3 q1 q2 q3 :: "'a::idom"
  assumes two: "(2::'a) \<noteq> 0"
    and "q1 = 4*p1*(1-p1)" "q2 = 4*p2*(1-p2)" "q3 = 4*p3*(1-p3)"
  shows "(q3 = q1 + q2 - q1*q2)
         \<longleftrightarrow> (p3 - (p1 + p2 - 2*p1*p2)) * (p3 - (2*p1*p2 - p1 - p2 + 1)) = 0"
proof -
  have h: "q3 + q1*q2 - (q1 + q2)
           = -4 * ((p3 - (p1 + p2 - 2*p1*p2)) * (p3 - (2*p1*p2 - p1 - p2 + 1)))"
    unfolding assms by (simp add: algebra_simps power2_eq_square)
  have "(q3 = q1 + q2 - q1*q2) \<longleftrightarrow> (q3 + q1*q2 = q1 + q2)"
    by (simp only: eq_diff_eq)
  also have "\<dots> \<longleftrightarrow> (q3 + q1*q2 - (q1 + q2) = 0)"
    by (simp only: right_minus_eq)
  also have "\<dots> \<longleftrightarrow> (p3 - (p1 + p2 - 2*p1*p2)) * (p3 - (2*p1*p2 - p1 - p2 + 1)) = 0"
    using four_ne_zero_idom[OF two] by (simp only: h) simp
  finally show ?thesis .
qed

theorem pythagoras_mid:
  fixes p1 p2 p3 :: "'a::idom"
  assumes two: "(2::'a) \<noteq> 0"
  shows "(4*p3*(1-p3) = 4*p1*(1-p1) + 4*p2*(1-p2) - (4*p1*(1-p1)) * (4*p2*(1-p2)))
         \<longleftrightarrow> (p3 = p1 + p2 - 2*p1*p2 \<or> p3 = 2*p1*p2 - p1 - p2 + 1)"
  using pythagoras_mid_aux[of "4*p1*(1-p1)" p1 "4*p2*(1-p2)" p2 "4*p3*(1-p3)" p3, OF two refl refl refl]
  by (simp add: mult_eq_0_iff)

thm_oracles pythagoras_mid_identity pythagoras_mid

end
