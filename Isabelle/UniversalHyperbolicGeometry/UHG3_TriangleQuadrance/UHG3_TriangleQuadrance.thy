(*  Title:      UHG3_TriangleQuadrance.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Following N. J. Wildberger, Universal Hyperbolic Geometry I (arXiv:0909.1377; Geom. Dedicata 163, 2013),
   II (KoG 14, 2010), III (KoG 15, 2011) and IV (KoG 16, 2012); thanks to the author for the theory.

   UHG III, Theorem 6 (Triangle quadrances and spreads).  In ortholinear coordinates the standard triangle
   a1 = [1:0:0], a2 = [0:1:0], a3 = [0:0:1] has the bilinear form on points given by the matrix
   A = [[1-bc, c-1, b-1], [c-1, 1-ac, a-1], [b-1, a-1, 1-ab]], and with D = abc - a - b - c + 2
        q1 = q(a2,a3) = a D / ((ab-1)(ac-1)),  q2 = q(a1,a3) = b D / ((ab-1)(bc-1)),
        q3 = q(a1,a2) = c D / ((ac-1)(bc-1)).
   For q1 this is 1 - q1 = (a-1)^2/((ab-1)(ac-1)).
*)

theory UHG3_TriangleQuadrance
  imports Complex_Main
begin

datatype 'a pt = P 'a 'a 'a

fun fA :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a pt \<Rightarrow> 'a pt \<Rightarrow> 'a" where
  "fA a b c (P x y z) (P x' y' z') =
     (1 - b*c) * x * x' + (1 - a*c) * y * y' + (1 - a*b) * z * z'
     + (c - 1) * (x*y' + y*x') + (b - 1) * (x*z' + z*x') + (a - 1) * (y*z' + z*y')"

definition qA :: "'a::field \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a pt \<Rightarrow> 'a pt \<Rightarrow> 'a" where
  "qA a b c u v = 1 - (fA a b c u v)^2 / (fA a b c u u * fA a b c v v)"

definition Dd :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "Dd a b c = a*b*c - a - b - c + 2"

lemma qA_aux:
  fixes Dn x y :: "'a::field"
  assumes "Dn \<noteq> 0" "Dn - x = y"
  shows "1 - x/Dn = y/Dn"
  using assms by (simp add: field_simps)

theorem triangle_quadrances:
  fixes a b c :: "'a::field"
  assumes "a*b - 1 \<noteq> 0" "a*c - 1 \<noteq> 0" "b*c - 1 \<noteq> 0"
  shows "qA a b c (P 0 1 0) (P 0 0 1) = a * Dd a b c / ((a*b - 1) * (a*c - 1))"
    and "qA a b c (P 1 0 0) (P 0 0 1) = b * Dd a b c / ((a*b - 1) * (b*c - 1))"
    and "qA a b c (P 1 0 0) (P 0 1 0) = c * Dd a b c / ((a*c - 1) * (b*c - 1))"
proof -
  have h1: "1 - a*c \<noteq> 0" and h2: "1 - a*b \<noteq> 0" and h3: "1 - b*c \<noteq> 0"
    using assms by (auto simp: algebra_simps)
  have n1: "(1 - a*c) * (1 - a*b) = (a*b - 1) * (a*c - 1)" by (simp add: algebra_simps)
  have n2: "(1 - b*c) * (1 - a*b) = (a*b - 1) * (b*c - 1)" by (simp add: algebra_simps)
  have n3: "(1 - b*c) * (1 - a*c) = (a*c - 1) * (b*c - 1)" by (simp add: algebra_simps)
  have e1: "qA a b c (P 0 1 0) (P 0 0 1) = 1 - (a-1)^2 / ((1 - a*c) * (1 - a*b))"
    by (simp add: qA_def)
  have e2: "qA a b c (P 1 0 0) (P 0 0 1) = 1 - (b-1)^2 / ((1 - b*c) * (1 - a*b))"
    by (simp add: qA_def)
  have e3: "qA a b c (P 1 0 0) (P 0 1 0) = 1 - (c-1)^2 / ((1 - b*c) * (1 - a*c))"
    by (simp add: qA_def)
  show "qA a b c (P 0 1 0) (P 0 0 1) = a * Dd a b c / ((a*b - 1) * (a*c - 1))"
    unfolding e1 n1
    apply (rule qA_aux)
     apply (metis assms(1) assms(2) mult_eq_0_iff)
    apply (simp add: Dd_def algebra_simps power2_eq_square)
    done
  show "qA a b c (P 1 0 0) (P 0 0 1) = b * Dd a b c / ((a*b - 1) * (b*c - 1))"
    unfolding e2 n2
    apply (rule qA_aux)
     apply (metis assms(1) assms(3) mult_eq_0_iff)
    apply (simp add: Dd_def algebra_simps power2_eq_square)
    done
  show "qA a b c (P 1 0 0) (P 0 1 0) = c * Dd a b c / ((a*c - 1) * (b*c - 1))"
    unfolding e3 n3
    apply (rule qA_aux)
     apply (metis assms(2) assms(3) mult_eq_0_iff)
    apply (simp add: Dd_def algebra_simps power2_eq_square)
    done
qed

thm_oracles triangle_quadrances

end
