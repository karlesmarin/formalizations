(*  Title:      UHG_Base.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Common notation for the formalizations of results from N. J. Wildberger, "Universal Hyperbolic Geometry" I-IV
   (I: arXiv:0909.1377, Geom. Dedicata 163, 2013; II: KoG 14, 2010; III: KoG 15, 2011; IV: KoG 16, 2012; thanks to the
   author for the theory): homogeneous coordinates [x : y : z] over a field, the bilinear form
   x1 x2 + y1 y2 - z1 z2, the join of two points (cross product), and the projective quadrance and spread
       q(a1,a2) = 1 - (a1.a2)^2 / ((a1.a1) (a2.a2)),   S(L1,L2) = 1 - (L1.L2)^2 / ((L1.L1) (L2.L2)).
   Only the representative vectors are used; every quantity below is scale invariant, as in the papers.

   Convention for `cross`: it is the ordinary vector (cross) product of the coordinate vectors.  Wildberger's join
   of points [x1:y1:z1] and [x2:y2:z2] is the line (y1 z2 - z1 y2 : z1 x2 - x1 z2 : -(x1 y2 - y1 x2)), i.e. the
   same vector with the sign of the THIRD coordinate changed (his lines satisfy l x + m y - n z = 0 for the form
   above; ours use the plain l x + m y + n z = 0).  This changes nothing that is used here:
   (a) the form `dot` of two joins, `Qd` of a join and `spread` of two joins are unchanged, because both vectors get
       the same sign flip in the third coordinate, whose contribution z1 z2 is even;
   (b) incidences are expressed with `det3` (collinear / concurrent), which does not see the convention;
   (c) a meet of two lines is the ordinary cross product of the line vectors in the same plain convention, so
       iterated joins and meets (as in UHG II Th. 55) are consistent.
   No theorem here mixes a point with a join through `dot` (a point-line `dot` WOULD depend on the flip).
*)

theory UHG_Base
  imports Complex_Main
begin

datatype 'a v3 = V 'a 'a 'a

fun dot :: "'a::comm_ring_1 v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a" where
  "dot (V x1 y1 z1) (V x2 y2 z2) = x1 * x2 + y1 * y2 - z1 * z2"

definition Qd :: "'a::comm_ring_1 v3 \<Rightarrow> 'a" where
  "Qd a = dot a a"

fun cross :: "'a::comm_ring_1 v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3" where
  "cross (V a b c) (V d e f) = V (b * f - c * e) (c * d - a * f) (a * e - b * d)"

fun lin :: "'a::comm_ring_1 \<Rightarrow> 'a v3 \<Rightarrow> 'a \<Rightarrow> 'a v3 \<Rightarrow> 'a v3" where
  "lin k (V x1 y1 z1) l (V x2 y2 z2) = V (k * x1 + l * x2) (k * y1 + l * y2) (k * z1 + l * z2)"

definition quad :: "'a::field v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a" where
  "quad a b = 1 - (dot a b)^2 / (Qd a * Qd b)"

text \<open>The spread between lines has the same formula as the quadrance between points (lines are triples
  (l : m : n) with the same form), so the same function is used and named separately for readability.\<close>

definition spread :: "'a::field v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a" where
  "spread L1 L2 = 1 - (dot L1 L2)^2 / (Qd L1 * Qd L2)"

fun det3 :: "'a::comm_ring_1 v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3 \<Rightarrow> 'a" where
  "det3 (V a b c) (V d e f) (V g h i) =
     a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)"

lemma dot_comm: "dot a b = dot b a"
  by (cases a; cases b) (simp add: algebra_simps)

lemma dot_cross:
  "dot (cross a b) (cross c d) = - (dot a c * dot b d - dot a d * dot b c)"
  by (cases a; cases b; cases c; cases d) (simp add: algebra_simps)

lemma Qd_cross: "Qd (cross a b) = - (Qd a * Qd b - (dot a b)^2)"
  by (simp add: Qd_def dot_cross dot_comm[of b a] power2_eq_square)

lemma dot_lin: "dot a (lin k b l c) = k * dot a b + l * dot a c"
  by (cases a; cases b; cases c) (simp add: algebra_simps)

lemma Qd_lin:
  "Qd (lin k a l b) = k^2 * Qd a + 2 * k * l * dot a b + l^2 * Qd b"
  by (cases a; cases b) (simp add: Qd_def algebra_simps power2_eq_square)

end
