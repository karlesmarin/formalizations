/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Cayley

/-!
# Normal resolvent and loss when separating the active component

For any complex operator M in finite dimension the inverse of M†M+q² with q positive is
constructed. Two spectral subspaces paired by M allow the sterile component of the two
transformed outputs to be controlled.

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

def shift (M : E →L[ℂ] E) (q : ℝ) :=
  star M * M + ((q:ℂ)^2) • (1 : E →L[ℂ] E)

theorem shift_eval (M : E →L[ℂ] E) (q : ℝ) (x : E) :
    shift M q x = star M (M x) + (q:ℂ)^2 • x := rfl

theorem shift_form (M : E →L[ℂ] E) (q : ℝ) (x y : E) :
    ⟪shift M q x,y⟫_ℂ = ⟪M x,M y⟫_ℂ + (q:ℂ)^2 * ⟪x,y⟫_ℂ := by
  rw [shift_eval,inner_add_left,star_eq_adjoint,adjoint_inner_left,inner_smul_left]
  simp

theorem shift_energy (M : E →L[ℂ] E) (q : ℝ) (x : E) :
    (⟪shift M q x,x⟫_ℂ).re = ‖M x‖^2 + q^2 * ‖x‖^2 := by
  rw [shift_form,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  change ((‖M x‖:ℂ)^2 + (q:ℂ)^2*(‖x‖:ℂ)^2).re = _
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]

variable [FiniteDimensional ℂ E]

theorem regular (M : E →L[ℂ] E) (hq : 0 < q) :
    Function.Bijective (shift M q).toLinearMap := by
  suffices hi : Function.Injective (shift M q).toLinearMap from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  intro x y he
  change shift M q x = shift M q y at he
  have hh := shift_energy M q (x-y)
  rw [map_sub,he,sub_self,inner_zero_left,Complex.zero_re] at hh
  by_contra ht
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  exact (show 0 < ‖M (x-y)‖^2 + q^2 * ‖x-y‖^2 by positivity).ne hh

def invShift (M : E →L[ℂ] E) (hq : 0 < q) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap
    (LinearEquiv.ofBijective (shift M q).toLinearMap (regular M hq)).symm.toLinearMap

theorem solve (M : E →L[ℂ] E) (hq : 0 < q) (x : E) :
    shift M q (invShift M hq x) = x :=
  (LinearEquiv.ofBijective (shift M q).toLinearMap (regular M hq)).apply_symm_apply x

theorem exchange (M : E →L[ℂ] E) (hq : 0 < q) (x : E) :
    invShift M hq (star M x) = star M (invShift (star M) hq x) := by
  apply (regular M hq).injective
  change shift M q _ = shift M q _
  rw [solve,shift_eval]
  conv_lhs => rw [← solve (star M) hq x,shift_eval,star_star,map_add,map_smul]

omit [FiniteDimensional ℂ E] in
theorem twin (l : Projection L) (k : Projection K) (hm : K * M = M * L) :
    L * star M = star M * K := by
  have hh := congrArg star hm.symm
  rwa [star_mul,star_mul,k.sym,l.sym] at hh

omit [FiniteDimensional ℂ E] in
theorem mirror (M : E →L[ℂ] E) (hq : 0 < q) (x : E) :
    ‖shift M q x - ((2*q^2:ℝ):ℂ) • x‖^2 + ‖((2*q:ℝ):ℂ) • M x‖^2 =
    ‖shift M q x‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,norm_smul]
  simp only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    shift_energy,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (show 0 < 2*q by positivity),
    abs_of_pos (show 0 < 2*q^2 by positivity)]
  ring

theorem transmission (h : Projection P) (l : Projection L) (k : Projection K)
    (hr : dim P = dim L) (hs : dim P = dim K)
    (hl : leak P L^2 ≤ d) (hk : leak P K^2 ≤ d) (hm : K*M = M*L)
    (hq : 0 < q) (hx : P (shift M q x) = shift M q x) :
    q^2 * (‖(1-P) (M x)‖^2 + q^2*‖(1-P) x‖^2) ≤
      min d (1/2)*(1-min d (1/2))*‖shift M q x‖^2 := by
  have ha (z : E) : (1-K) (M z) = M ((1-L) z) := by
    change M z - (K*M) z = M (z-L z)
    rw [hm,map_sub]; rfl
  have hb (z : E) : (1-L) (star M z) = star M ((1-K) z) := by
    change star M z - (L*star M) z = star M (z-K z)
    rw [twin l k hm,map_sub]; rfl
  have hc : (1-L) (shift M q x) = shift M q ((1-L) x) := by
    rw [shift_eval,shift_eval,map_add,hb,ha,map_smul]
  have hi := mirror M hq x
  have hh := attenuation h l k hr hs hl hk hx hi (by
    rw [map_sub,hc,map_smul,map_smul,ha]
    exact mirror M hq _)
  have he : (1-P) (shift M q x) = 0 := by simp [hx]
  rw [map_sub,he,zero_sub,norm_neg,map_smul,map_smul,norm_smul,norm_smul] at hh
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < 2*q by positivity),
    abs_of_pos (show 0 < 2*q^2 by positivity)] at hh
  linear_combination hh/4

end GHUX.Envelope
