(*  Title:      UHG2_Reflection.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Following N. J. Wildberger, Universal Hyperbolic Geometry I (arXiv:0909.1377; Geom. Dedicata 163, 2013),
   II (KoG 14, 2010), III (KoG 15, 2011) and IV (KoG 16, 2012); thanks to the author for the theory.

   UHG II, Section 8: the matrix of the reflection sigma_a for a = [u : v : w], acting on row vectors
   b = [x : y : z] by b |-> b M.  The (3,3) entry is -(u^2 + v^2 + w^2); it sends the null point alpha to the other
   null point on the line alpha a.

   The matrix fixes a, M^2 = Q^2 I, M J M^T = M^T J M = Q^2 J (Q = u^2+v^2-w^2, J = diag(1,1,-1)), preserves the
   form and null points, and sends every point alpha to a point on the line alpha a.
*)

theory UHG2_Reflection
  imports UHG_Base.UHG_Base
begin

datatype 'a m3 = M 'a 'a 'a 'a 'a 'a 'a 'a 'a

fun vm :: "'a::comm_ring_1 v3 \<Rightarrow> 'a m3 \<Rightarrow> 'a v3" where
  "vm (V x y z) (M a b c d e f g h i) =
     V (x*a + y*d + z*g) (x*b + y*e + z*h) (x*c + y*f + z*i)"

fun mm :: "'a::comm_ring_1 m3 \<Rightarrow> 'a m3 \<Rightarrow> 'a m3" where
  "mm (M a1 a2 a3 a4 a5 a6 a7 a8 a9) (M b1 b2 b3 b4 b5 b6 b7 b8 b9) =
     M (a1*b1 + a2*b4 + a3*b7) (a1*b2 + a2*b5 + a3*b8) (a1*b3 + a2*b6 + a3*b9)
       (a4*b1 + a5*b4 + a6*b7) (a4*b2 + a5*b5 + a6*b8) (a4*b3 + a5*b6 + a6*b9)
       (a7*b1 + a8*b4 + a9*b7) (a7*b2 + a8*b5 + a9*b8) (a7*b3 + a8*b6 + a9*b9)"

fun mt :: "'a m3 \<Rightarrow> 'a m3" where
  "mt (M a b c d e f g h i) = M a d g b e h c f i"

fun smv :: "'a::comm_ring_1 \<Rightarrow> 'a v3 \<Rightarrow> 'a v3" where
  "smv l (V x y z) = V (l*x) (l*y) (l*z)"

definition Jm :: "'a::comm_ring_1 m3" where
  "Jm = M 1 0 0 0 1 0 0 0 (-1)"

definition scI :: "'a::comm_ring_1 \<Rightarrow> 'a m3" where
  "scI l = M l 0 0 0 l 0 0 0 l"

definition scJ :: "'a::comm_ring_1 \<Rightarrow> 'a m3" where
  "scJ l = M l 0 0 0 l 0 0 0 (-l)"

text \<open>The matrix of sigma_a.\<close>

fun refl :: "'a::comm_ring_1 v3 \<Rightarrow> 'a m3" where
  "refl (V u v w) =
     M (u^2 - v^2 + w^2) (2*u*v) (2*u*w)
       (2*u*v) (v^2 + w^2 - u^2) (2*v*w)
       (-2*u*w) (-2*v*w) (-(u^2 + v^2 + w^2))"

subsection \<open>Properties of the matrix\<close>

theorem refl_fixes_a: "vm a (refl a) = smv (Qd a) a"
  by (cases a) (simp add: Qd_def algebra_simps power2_eq_square)

theorem refl_involution: "mm (refl a) (refl a) = scI ((Qd a)^2)"
  by (cases a) (simp add: Qd_def scI_def algebra_simps power2_eq_square)

theorem refl_preserves_form_rows: "mm (mm (refl a) Jm) (mt (refl a)) = scJ ((Qd a)^2)"
  by (cases a) (simp add: Qd_def Jm_def scJ_def algebra_simps power2_eq_square)

theorem refl_preserves_form_cols: "mm (mm (mt (refl a)) Jm) (refl a) = scJ ((Qd a)^2)"
  by (cases a) (simp add: Qd_def Jm_def scJ_def algebra_simps power2_eq_square)

theorem refl_dot: "dot (vm b (refl a)) (vm c (refl a)) = (Qd a)^2 * dot b c"
  by (cases a; cases b; cases c) (simp add: Qd_def algebra_simps power2_eq_square)

theorem refl_null_to_null:
  assumes "dot b b = 0"
  shows "dot (vm b (refl a)) (vm b (refl a)) = 0"
  using assms by (simp add: refl_dot)

theorem refl_on_line: "det3 b a (vm b (refl a)) = 0"
  by (cases a; cases b) (simp add: algebra_simps power2_eq_square)

subsection \<open>An example: the null point goes to the other null point\<close>

text \<open>Over the rationals, a = [1:0:0] and the null point alpha = [1:0:1].  The line a alpha is not null, so
  sigma_a sends alpha to the other null point [1:0:-1].\<close>

theorem reflection_example_null_point:
  "vm (V 1 0 1) (refl (V 1 0 0)) = (V 1 0 (-1) :: rat v3)"
  by simp

theorem reflection_example_setup:
  "dot (V 1 0 1) (V 1 0 1) = (0 :: rat)"
  "Qd (cross (V 1 0 0) (V 1 0 1)) \<noteq> (0 :: rat)"
  by (simp_all add: Qd_def)

thm_oracles refl_fixes_a refl_involution refl_preserves_form_rows refl_preserves_form_cols refl_null_to_null refl_on_line reflection_example_null_point reflection_example_setup

end
