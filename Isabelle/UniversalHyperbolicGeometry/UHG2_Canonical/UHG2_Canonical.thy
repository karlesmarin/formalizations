(*  Title:      UHG2_Canonical.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Following N. J. Wildberger, Universal Hyperbolic Geometry I (arXiv:0909.1377; Geom. Dedicata 163, 2013),
   II (KoG 14, 2010), III (KoG 15, 2011) and IV (KoG 16, 2012); thanks to the author for the theory.

   UHG II, Theorem 55 (Canonical points).  Points are homogeneous vectors, the join (line through two points) and the
   meet (point on two lines) are both the cross product.  The statement is purely projective (nullness of the alpha_i
   plays no role), so it is first given in the coordinate frame alpha1 = [1:0:0], alpha2 = [0:1:0],
   alpha3 = [0:0:1]; points on a side are given by their coordinates.  The same statement for an arbitrary triple
   a1 a2 a3 is obtained below (section "General triple") by transporting the frame statement along the change of
   coordinates comb a1 a2 a3 (joins become joins of the dual frame, meets scale by det3 a1 a2 a3); see
   canonical_b3_general_on_side.

   Construction:  x2 = (a1a3)(y3 b1), y2 = (a1a3)(x3 b1), x1 = (a2a3)(y3 b2), y1 = (a2a3)(x3 b2).
   Claim: b3 = (x1 y2)(x2 y1) lies on a1a2.
*)

theory UHG2_Canonical
  imports UHG_Base.UHG_Base
begin

definition e1 :: "'a::comm_ring_1 v3" where "e1 = V 1 0 0"
definition e2 :: "'a::comm_ring_1 v3" where "e2 = V 0 1 0"
definition e3 :: "'a::comm_ring_1 v3" where "e3 = V 0 0 1"

text \<open>x3 = [s1:s2:0], y3 = [t1:t2:0] on a1a2; b1 = [0:u2:u3] on a2a3; b2 = [w1:0:w3] on a1a3.\<close>

definition cx2 :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a v3" where
  "cx2 s1 s2 t1 t2 u2 u3 = cross (cross e1 e3) (cross (V t1 t2 0) (V 0 u2 u3))"
definition cy2 :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a v3" where
  "cy2 s1 s2 t1 t2 u2 u3 = cross (cross e1 e3) (cross (V s1 s2 0) (V 0 u2 u3))"
definition cx1 :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a v3" where
  "cx1 s1 s2 t1 t2 w1 w3 = cross (cross e2 e3) (cross (V t1 t2 0) (V w1 0 w3))"
definition cy1 :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a v3" where
  "cy1 s1 s2 t1 t2 w1 w3 = cross (cross e2 e3) (cross (V s1 s2 0) (V w1 0 w3))"

definition b3_canonical where
  "b3_canonical s1 s2 t1 t2 u2 u3 w1 w3 =
     cross (cross (cx1 s1 s2 t1 t2 w1 w3) (cy2 s1 s2 t1 t2 u2 u3))
           (cross (cx2 s1 s2 t1 t2 u2 u3) (cy1 s1 s2 t1 t2 w1 w3))"

theorem canonical_b3_on_side:
  "det3 (b3_canonical s1 s2 t1 t2 u2 u3 w1 w3) e1 e2 = 0"
  by (simp add: b3_canonical_def cx1_def cx2_def cy1_def cy2_def e1_def e2_def e3_def algebra_simps)

text \<open>In an example (x3 = [1:2:0], y3 = [3:1:0], b1 = [0:1:2], b2 = [2:0:5] over the rationals) b3 is not the
  zero vector (so "b3 on a1a2" is not vacuous): b3 = (-150, 80, 0).\<close>

theorem canonical_b3_example_value:
  "b3_canonical 1 2 3 1 1 2 2 5 = (V (-150) 80 0 :: rat v3)"
  by (simp add: b3_canonical_def cx1_def cx2_def cy1_def cy2_def e1_def e2_def e3_def)

theorem canonical_b3_example_nonzero:
  "b3_canonical 1 2 3 1 1 2 2 5 \<noteq> (V 0 0 0 :: rat v3)"
  by (simp add: canonical_b3_example_value)

section \<open>General triple (reduction to the frame)\<close>

text \<open>The same construction for an arbitrary triple a1 a2 a3 of vectors, with the side points given as
  combinations: x3 = s1 a1 + s2 a2, y3 = t1 a1 + t2 a2, b1 = u2 a2 + u3 a3, b2 = w1 a1 + w3 a3.\<close>

definition gx2 where "gx2 a1 a2 a3 s1 s2 t1 t2 u2 u3 =
  cross (cross a1 a3) (cross (lin t1 a1 t2 a2) (lin u2 a2 u3 a3))"
definition gy2 where "gy2 a1 a2 a3 s1 s2 t1 t2 u2 u3 =
  cross (cross a1 a3) (cross (lin s1 a1 s2 a2) (lin u2 a2 u3 a3))"
definition gx1 where "gx1 a1 a2 a3 s1 s2 t1 t2 w1 w3 =
  cross (cross a2 a3) (cross (lin t1 a1 t2 a2) (lin w1 a1 w3 a3))"
definition gy1 where "gy1 a1 a2 a3 s1 s2 t1 t2 w1 w3 =
  cross (cross a2 a3) (cross (lin s1 a1 s2 a2) (lin w1 a1 w3 a3))"

definition gb3 where "gb3 a1 a2 a3 s1 s2 t1 t2 u2 u3 w1 w3 =
  cross (cross (gx1 a1 a2 a3 s1 s2 t1 t2 w1 w3) (gy2 a1 a2 a3 s1 s2 t1 t2 u2 u3))
        (cross (gx2 a1 a2 a3 s1 s2 t1 t2 u2 u3) (gy1 a1 a2 a3 s1 s2 t1 t2 w1 w3))"

fun comb :: "'a::comm_ring_1 v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3" where
  "comb (V a b c) (V d e f) (V g h i) (V p q r) = V (p*a+q*d+r*g) (p*b+q*e+r*h) (p*c+q*f+r*i)"

text \<open>comb a1 a2 a3 v is the point with coordinates v in the frame a1 a2 a3 (the projective change of
  coordinates); cof a1 a2 a3 l is the line with coordinates l in the dual frame (a2a3, a3a1, a1a2).\<close>

definition cof :: "'a::comm_ring_1 v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3" where
  "cof a1 a2 a3 = comb (cross a2 a3) (cross a3 a1) (cross a1 a2)"

fun sm :: "'a::comm_ring_1 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3" where
  "sm k (V x y z) = V (k*x) (k*y) (k*z)"

lemma join_comb: "cross (comb a1 a2 a3 v) (comb a1 a2 a3 w) = cof a1 a2 a3 (cross v w)"
  by (cases a1; cases a2; cases a3; cases v; cases w) (simp add: cof_def algebra_simps)

lemma meet_cof:
  "cross (cof a1 a2 a3 l) (cof a1 a2 a3 m) = sm (det3 a1 a2 a3) (comb a1 a2 a3 (cross l m))"
  by (cases a1; cases a2; cases a3; cases l; cases m) (simp add: cof_def algebra_simps)

lemma cross_sm_left: "cross (sm k u) w = sm k (cross u w)"
  by (cases u; cases w) (simp add: algebra_simps)

lemma cross_sm_right: "cross u (sm k w) = sm k (cross u w)"
  by (cases u; cases w) (simp add: algebra_simps)

lemma sm_sm: "sm k (sm l u) = sm (k*l) u"
  by (cases u) (simp add: algebra_simps)

lemma cof_sm: "cof a1 a2 a3 (sm k u) = sm k (cof a1 a2 a3 u)"
  by (cases a1; cases a2; cases a3; cases u) (simp add: cof_def algebra_simps)

lemma comb_sm: "comb a1 a2 a3 (sm k u) = sm k (comb a1 a2 a3 u)"
  by (cases a1; cases a2; cases a3; cases u) (simp add: algebra_simps)

lemma comb_e: "comb a1 a2 a3 (V 1 0 0) = a1" "comb a1 a2 a3 (V 0 1 0) = a2" "comb a1 a2 a3 (V 0 0 1) = a3"
  by (cases a1; cases a2; cases a3; simp)+

lemma comb_lin2: "comb a1 a2 a3 (V p q 0) = lin p a1 q a2" "comb a1 a2 a3 (V 0 q r) = lin q a2 r a3"
  "comb a1 a2 a3 (V p 0 r) = lin p a1 r a3"
  by (cases a1; cases a2; cases a3; simp)+

lemma det3_comb: "det3 (comb a1 a2 a3 v) a1 a2 = det3 a1 a2 a3 * det3 v (V 1 0 0) (V 0 1 0)"
  by (cases a1; cases a2; cases a3; cases v) (simp add: algebra_simps)

lemma det3_sm: "det3 (sm k u) a b = k * det3 u a b"
  by (cases u; cases a; cases b) (simp add: algebra_simps)

lemma cross_four:
  "cross (cross (comb a1 a2 a3 p) (comb a1 a2 a3 q)) (cross (comb a1 a2 a3 r) (comb a1 a2 a3 s))
   = sm (det3 a1 a2 a3) (comb a1 a2 a3 (cross (cross p q) (cross r s)))"
  by (simp only: join_comb meet_cof)

theorem canonical_b3_general_on_side:
  fixes a1 a2 a3 :: "'a::comm_ring_1 v3"
  shows "det3 (gb3 a1 a2 a3 s1 s2 t1 t2 u2 u3 w1 w3) a1 a2 = 0"
proof -
  define D where "D = det3 a1 a2 a3"
  define C where "C = cof a1 a2 a3"
  have k1: "comb a1 a2 a3 e1 = a1" unfolding e1_def by (rule comb_e(1))
  have k2: "comb a1 a2 a3 e2 = a2" unfolding e2_def by (rule comb_e(2))
  have k3: "comb a1 a2 a3 e3 = a3" unfolding e3_def by (rule comb_e(3))
  have gx2: "gx2 a1 a2 a3 s1 s2 t1 t2 u2 u3 = sm D (comb a1 a2 a3 (cx2 s1 s2 t1 t2 u2 u3))"
  proof -
    have "gx2 a1 a2 a3 s1 s2 t1 t2 u2 u3 =
      cross (cross (comb a1 a2 a3 e1) (comb a1 a2 a3 e3)) (cross (comb a1 a2 a3 (V t1 t2 0)) (comb a1 a2 a3 (V 0 u2 u3)))"
      unfolding gx2_def by (simp only: k1 k3 comb_lin2)
    also have "\<dots> = sm D (comb a1 a2 a3 (cx2 s1 s2 t1 t2 u2 u3))"
      unfolding D_def cx2_def by (rule cross_four)
    finally show ?thesis .
  qed
  have gy2: "gy2 a1 a2 a3 s1 s2 t1 t2 u2 u3 = sm D (comb a1 a2 a3 (cy2 s1 s2 t1 t2 u2 u3))"
  proof -
    have "gy2 a1 a2 a3 s1 s2 t1 t2 u2 u3 =
      cross (cross (comb a1 a2 a3 e1) (comb a1 a2 a3 e3)) (cross (comb a1 a2 a3 (V s1 s2 0)) (comb a1 a2 a3 (V 0 u2 u3)))"
      unfolding gy2_def by (simp only: k1 k3 comb_lin2)
    also have "\<dots> = sm D (comb a1 a2 a3 (cy2 s1 s2 t1 t2 u2 u3))"
      unfolding D_def cy2_def by (rule cross_four)
    finally show ?thesis .
  qed
  have gx1: "gx1 a1 a2 a3 s1 s2 t1 t2 w1 w3 = sm D (comb a1 a2 a3 (cx1 s1 s2 t1 t2 w1 w3))"
  proof -
    have "gx1 a1 a2 a3 s1 s2 t1 t2 w1 w3 =
      cross (cross (comb a1 a2 a3 e2) (comb a1 a2 a3 e3)) (cross (comb a1 a2 a3 (V t1 t2 0)) (comb a1 a2 a3 (V w1 0 w3)))"
      unfolding gx1_def by (simp only: k2 k3 comb_lin2)
    also have "\<dots> = sm D (comb a1 a2 a3 (cx1 s1 s2 t1 t2 w1 w3))"
      unfolding D_def cx1_def by (rule cross_four)
    finally show ?thesis .
  qed
  have gy1: "gy1 a1 a2 a3 s1 s2 t1 t2 w1 w3 = sm D (comb a1 a2 a3 (cy1 s1 s2 t1 t2 w1 w3))"
  proof -
    have "gy1 a1 a2 a3 s1 s2 t1 t2 w1 w3 =
      cross (cross (comb a1 a2 a3 e2) (comb a1 a2 a3 e3)) (cross (comb a1 a2 a3 (V s1 s2 0)) (comb a1 a2 a3 (V w1 0 w3)))"
      unfolding gy1_def by (simp only: k2 k3 comb_lin2)
    also have "\<dots> = sm D (comb a1 a2 a3 (cy1 s1 s2 t1 t2 w1 w3))"
      unfolding D_def cy1_def by (rule cross_four)
    finally show ?thesis .
  qed
  have "gb3 a1 a2 a3 s1 s2 t1 t2 u2 u3 w1 w3
      = cross (cross (sm D (comb a1 a2 a3 (cx1 s1 s2 t1 t2 w1 w3))) (sm D (comb a1 a2 a3 (cy2 s1 s2 t1 t2 u2 u3))))
              (cross (sm D (comb a1 a2 a3 (cx2 s1 s2 t1 t2 u2 u3))) (sm D (comb a1 a2 a3 (cy1 s1 s2 t1 t2 w1 w3))))"
    by (simp only: gb3_def gx1 gx2 gy1 gy2)
  also have "\<dots> = sm (D*D*(D*D)) (cross (C (cross (cx1 s1 s2 t1 t2 w1 w3) (cy2 s1 s2 t1 t2 u2 u3)))
                                         (C (cross (cx2 s1 s2 t1 t2 u2 u3) (cy1 s1 s2 t1 t2 w1 w3))))"
    by (simp only: cross_sm_left cross_sm_right sm_sm C_def join_comb)
  also have "\<dots> = sm (D*D*(D*D)) (sm D (comb a1 a2 a3 (b3_canonical s1 s2 t1 t2 u2 u3 w1 w3)))"
    by (simp only: C_def D_def meet_cof b3_canonical_def)
  finally have key: "gb3 a1 a2 a3 s1 s2 t1 t2 u2 u3 w1 w3
      = sm (D*D*(D*D)) (sm D (comb a1 a2 a3 (b3_canonical s1 s2 t1 t2 u2 u3 w1 w3)))" .
  show ?thesis
    by (simp add: key det3_sm det3_comb canonical_b3_on_side[unfolded e1_def e2_def] D_def)
qed

text \<open>The frame case is the special case a1 = e1, a2 = e2, a3 = e3 (non-collinearity is not even needed: the
  incidence is a polynomial identity).\<close>

thm_oracles canonical_b3_on_side canonical_b3_example_value canonical_b3_example_nonzero canonical_b3_general_on_side

end
