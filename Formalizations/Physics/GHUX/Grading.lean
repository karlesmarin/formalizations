/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Shift

/-!
# Grading identity and bilinear estimate

In finite complex dimension the term that reverses the grading and the perturbation that
preserves it are separated. The identity is proved over the two normal resolvents of M and M†
without presupposing the bound or the doubled Cayley transformation.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
noncomputable section
namespace GHUX.Envelope
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {P L K : (E →L[ℂ] E)} {x y : E}
variable {M V G : E →L[ℂ] E} {q d : ℝ}

variable {D : E →L[ℂ] E}

structure Graded (P D V G : E →L[ℂ] E) : Prop where
  active : Projection P
  sym : star G = G
  invol : G*G = 1
  positive : G*P = P
  odd : G*D = -(D*G)
  even : G*V = V*G
  right : V*P = 0
  left : P*V = 0

private theorem supported (h : Projection P) (hu : P*V = 0) (hv : V*P = 0)
    (x y : E) : ‖⟪x,V y⟫_ℂ‖ ≤ ‖V‖*‖(1-P) x‖*‖(1-P) y‖ := by
  have he : ⟪(1-P) x,V ((1-P) y)⟫_ℂ = ⟪x,V y⟫_ℂ := by
    change ⟪x-P x,V (y-P y)⟫_ℂ = _
    rw [map_sub,← mul_apply_eq_comp V P,hv,inner_sub_left,h.flip]
    simp only [zero_apply,sub_zero]
    rw [← mul_apply_eq_comp P V,hu]
    simp
  rw [← he]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (V.le_opNorm _)
    (norm_nonneg _)).trans (le_of_eq (by ring)))

namespace Graded

theorem flipG (h : Graded P D V G) (x y : E) : ⟪G x,y⟫_ℂ = ⟪x,G y⟫_ℂ := by
  calc
    _ = ⟪star G x,y⟫_ℂ := by rw [h.sym]
    _ = _ := adjoint_inner_left G y x

theorem conserve (h : Graded P D V G) (x : E) : ‖G x‖ = ‖x‖ := by
  have hh : ⟪G x,G x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [h.flipG,← mul_apply_eq_comp G G,h.invol,one_apply_eq_self]
  simp only [inner_self_eq_norm_sq_to_K] at hh
  have hh' : ‖G x‖^2 = ‖x‖^2 := by exact_mod_cast hh
  nlinarith only [hh',norm_nonneg x,norm_nonneg (G x)]

theorem norm_even (h : Graded P D V G) : ‖V*G‖ ≤ ‖V‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [mul_apply_eq_comp,← h.conserve x]
  exact V.le_opNorm _

theorem supported_even (h : Graded P D V G) (x y : E) :
    ‖⟪x,(V*G) y⟫_ℂ‖ ≤ ‖V‖*‖(1-P) x‖*‖(1-P) y‖ := by
  have ha : P*(V*G) = 0 := by rw [← mul_assoc,h.left,zero_mul]
  have hb : (V*G)*P = 0 := by rw [mul_assoc,h.positive,h.right]
  exact (supported h.active ha hb x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.norm_even (norm_nonneg _))
      (norm_nonneg _))

theorem anti (h : Graded P D V G) (hm : M = D+V) :
    M*G + G*M = V*G + V*G := by
  rw [hm,add_mul,mul_add,h.odd,h.even]
  abel

theorem bilinear (h : Graded P D V G) (hm : M = D+V)
    (hx : G (shift M q x) = shift M q x)
    (hy : G (shift (star M) q y) = shift (star M) q y) :
    ⟪shift M q x,star M y⟫_ℂ = ⟪M x,(V*G) (star M y)⟫_ℂ +
      (q:ℂ)^2 * ⟪x,star (V*G) y⟫_ℂ := by
  have he : ⟪shift M q x,star M y⟫_ℂ = ⟪M x,shift (star M) q y⟫_ℂ := by
    rw [shift_form,shift_eval,star_star,inner_add_right,inner_smul_right,
      star_eq_adjoint,adjoint_inner_right M x y]
  have h1 : ⟪shift M q x,star M y⟫_ℂ = ⟪M x,M (G (star M y))⟫_ℂ +
      (q:ℂ)^2 * ⟪x,G (star M y)⟫_ℂ := by
    rw [← hx,h.flipG,shift_form]
  have h2 : ⟪shift M q x,star M y⟫_ℂ = ⟪M x,G (M (star M y))⟫_ℂ +
      (q:ℂ)^2 * ⟪x,star M (G y)⟫_ℂ := by
    rw [he,← hy,shift_eval,star_star,map_add,map_smul,inner_add_right,
      inner_smul_right,star_eq_adjoint,adjoint_inner_right M x (G y)]
  have h3 : ⟪M x,M (G (star M y))⟫_ℂ + ⟪M x,G (M (star M y))⟫_ℂ =
      ⟪M x,(V*G) (star M y)⟫_ℂ + ⟪M x,(V*G) (star M y)⟫_ℂ := by
    rw [← inner_add_right,← inner_add_right]
    change ⟪M x,(M*G+G*M) (star M y)⟫_ℂ = _
    rw [h.anti hm]; rfl
  have ha : G*star M + star M*G = star (V*G)+star (V*G) := by
    have hh := congrArg star (h.anti hm)
    rw [star_add,star_add,star_mul,star_mul G M,h.sym] at hh
    exact hh
  have h4 : ⟪x,G (star M y)⟫_ℂ + ⟪x,star M (G y)⟫_ℂ =
      ⟪x,star (V*G) y⟫_ℂ + ⟪x,star (V*G) y⟫_ℂ := by
    rw [← inner_add_right,← inner_add_right]
    change ⟪x,(G*star M+star M*G) y⟫_ℂ = _
    rw [ha]; rfl
  linear_combination (h1+h2+h3+(q:ℂ)^2*h4)/2

theorem bilinear_bound (h : Graded P D V G) (hm : M = D+V)
    (hx : G (shift M q x) = shift M q x)
    (hy : G (shift (star M) q y) = shift (star M) q y) :
    ‖⟪shift M q x,star M y⟫_ℂ‖ ≤ ‖V‖*(‖(1-P) (M x)‖*‖(1-P) (star M y)‖ +
      q^2 * ‖(1-P) x‖ * ‖(1-P) y‖) := by
  rw [h.bilinear hm hx hy]
  refine (norm_add_le _ _).trans ?_
  have hi : ‖⟪x,star (V*G) y⟫_ℂ‖ = ‖⟪y,(V*G) x⟫_ℂ‖ := by
    rw [star_eq_adjoint,adjoint_inner_right,norm_inner_symm]
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,hi]
  exact (add_le_add (h.supported_even _ _) (mul_le_mul_of_nonneg_left (h.supported_even _ _)
    (sq_nonneg _))).trans (le_of_eq (by ring))

end Graded

private theorem combine {a b c e X Y z : ℝ} (hz : 0 ≤ z)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : q^2*(a^2+q^2*c^2) ≤ z*X^2)
    (hb : q^2*(b^2+q^2*e^2) ≤ z*Y^2) :
    q^2*(a*b + q^2*c*e) ≤ z*X*Y := by
  apply le_of_sq_le_sq _ (by positivity)
  have hh := mul_le_mul ha hb (by positivity) (by positivity)
  linear_combination hh + sq_nonneg (q^3*(a*e-b*c))

variable [FiniteDimensional ℂ E]

def block (P M : E →L[ℂ] E) (hq : 0 < q) : E →L[ℂ] E :=
  P * invShift M hq * star M * P

theorem entry_bound (h : Graded P D V G) (hm : M = D+V)
    (l : Projection L) (k : Projection K) (hr : dim P = dim L) (hs : dim P = dim K)
    (hl : leak P L^2 ≤ d) (hk : leak P K^2 ≤ d) (hspec : K*M = M*L)
    (hq : 0 < q) (a b : E) :
    q^2 * ‖⟪a,block P M hq b⟫_ℂ‖ ≤
      ‖V‖*min d (1/2)*(1-min d (1/2))*‖a‖*‖b‖ := by
  let x := invShift M hq (P a)
  let y := invShift (star M) hq (P b)
  have hx : shift M q x = P a := solve M hq _
  have hy : shift (star M) q y = P b := solve _ hq _
  have hxg : G (shift M q x) = shift M q x := by rw [hx,← mul_apply_eq_comp G P,h.positive]
  have hyg : G (shift (star M) q y) = shift (star M) q y := by
    rw [hy,← mul_apply_eq_comp G P,h.positive]
  have he : ⟪a,block P M hq b⟫_ℂ = ⟪shift M q x,star M y⟫_ℂ := by
    change ⟪a,P (invShift M hq (star M (P b)))⟫_ℂ = _
    rw [← h.active.flip,hx,exchange]
  have ha := transmission (x := x) h.active l k hr hs hl hk hspec hq
    (by rw [hx,h.active.idem])
  have hb := transmission (x := y) h.active k l hs hr hk hl (twin l k hspec) hq
    (by rw [hy,h.active.idem])
  rw [hx] at ha
  rw [hy] at hb
  have hn := (sq_nonneg _).trans hl
  have ho : 0 ≤ min d (1/2) := le_min hn (by norm_num)
  have hp : 0 ≤ 1 - min d (1/2) := sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num))
  have hi := combine (mul_nonneg ho hp) (norm_nonneg _) (norm_nonneg _) ha hb
  rw [he]
  refine (mul_le_mul_of_nonneg_left (h.bilinear_bound hm hxg hyg) (sq_nonneg _)).trans ?_
  rw [mul_left_comm (q^2) ‖V‖]
  refine (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  gcongr
  · exact h.active.short _
  · exact h.active.short _

theorem envelope_abstract (h : Graded P D V G) (hm : M = D+V)
    (l : Projection L) (k : Projection K) (hr : dim P = dim L) (hs : dim P = dim K)
    (hl : leak P L^2 ≤ d) (hk : leak P K^2 ≤ d) (hspec : K*M = M*L)
    (hq : 0 < q) :
    q^2 * ‖block P M hq‖ ≤ ‖V‖*min d (1/2)*(1-min d (1/2)) := by
  have hn := (sq_nonneg _).trans hl
  have ho : 0 ≤ min d (1/2) := le_min hn (by norm_num)
  have hp : 0 ≤ 1 - min d (1/2) := sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num))
  rw [mul_comm (q^2),← le_div_iff₀ (by positivity : 0 < q^2)]
  apply opNorm_le_bound _ (by positivity)
  intro x
  have hh := entry_bound h hm l k hr hs hl hk hspec hq (block P M hq x) x
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at hh
  change q^2 * ‖(‖block P M hq x‖:ℂ)‖^2 ≤ _ at hh
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
  by_cases hz : block P M hq x = 0
  · rw [hz,norm_zero]; positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < q^2)]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linear_combination hh

end GHUX.Envelope
