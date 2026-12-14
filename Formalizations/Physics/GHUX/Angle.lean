/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.LinearCombination

/-!
# Angle between two projections of equal rank

For complex orthogonal projections of equal finite rank, the symmetry of the leakage norm is
proved. It is proved in operator norm from the inner product, without using perturbations or a
Weyl inequality.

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

structure Projection (P : (E →L[ℂ] E)) : Prop where
  sym : star P = P
  idem : ∀ x, P (P x) = P x

def dim (P : (E →L[ℂ] E)) := Module.finrank ℂ P.toLinearMap.range

def leak (P L : (E →L[ℂ] E)) := ‖(1-L)*P‖

namespace Projection

theorem flip (h : Projection P) (x y : E) : ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ := by
  calc
    _ = ⟪star P x,y⟫_ℂ := by rw [h.sym]
    _ = _ := adjoint_inner_left P y x

theorem perp (h : Projection P) : Projection (1-P) where
  sym := by rw [star_sub,star_one,h.sym]
  idem x := by simp [h.idem]

theorem pivot (h : Projection P) (x y : E) : ⟪P x,P y⟫_ℂ = ⟪x,P y⟫_ℂ := by
  rw [h.flip,h.idem]

theorem partition (h : Projection P) (x y : E) :
    ⟪x,y⟫_ℂ = ⟪P x,P y⟫_ℂ + ⟪(1-P) x,(1-P) y⟫_ℂ := by
  rw [h.pivot,h.perp.pivot,sub_apply,one_apply_eq_self,inner_sub_right,add_sub_cancel]

theorem pyth (h : Projection P) (x : E) :
    ‖x‖^2 = ‖P x‖^2 + ‖(1-P) x‖^2 := by
  have hh := h.partition x x
  simp only [inner_self_eq_norm_sq_to_K] at hh
  exact_mod_cast hh

theorem short (h : Projection P) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  nlinarith only [h.pyth x,sq_nonneg ‖(1-P) x‖,norm_nonneg x]

theorem fixed (h : Projection P) (x : P.toLinearMap.range) : P x = (x:E) := by
  obtain ⟨_,y,rfl⟩ := x
  exact h.idem y

end Projection

variable [FiniteDimensional ℂ E]

theorem incident (h : Projection P) (h0 : ∀ x, P x = x → L x = 0 → x = 0) :
    dim P ≤ dim L ∧ (dim P = dim L → ∀ y, L y = y → ∃ x, P x = x ∧ L x = y) := by
  let f := L.toLinearMap.rangeRestrict.comp P.toLinearMap.range.subtype
  have hf : Function.Injective f := by
    intro x y he
    have hh : L x = L y := congrArg Subtype.val he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h0
    · rw [map_sub,h.fixed,h.fixed]
    · rw [map_sub,hh,sub_self]
  refine ⟨LinearMap.finrank_le_finrank_of_injective hf, ?_⟩
  intro hd y hy
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hf
  obtain ⟨x,hx⟩ := hs ⟨y,y,hy⟩
  exact ⟨x,h.fixed x,congrArg Subtype.val hx⟩

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem leak_bound (hx : P x = x) (L : (E →L[ℂ] E)) : ‖(1-L) x‖ ≤ leak P L*‖x‖ := by
  have hh := ((1-L)*P).le_opNorm x
  rwa [mul_apply_eq_comp,hx] at hh

omit [FiniteDimensional ℂ E] in
private theorem angular (h : Projection P) (k : Projection L)
    (hx : P x = x) : ‖(1-P) (L x)‖ ≤ leak P L * ‖L x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have hi : ‖L x‖^2 ≤ ‖P (L x)‖ * ‖x‖ := by
    have hn := (@norm_inner_le_norm ℂ E _ _ _ (P (L x)) x)
    rw [h.flip,hx,k.flip,← k.pivot] at hn
    simpa [inner_self_eq_norm_sq_to_K] using hn
  have hj : ‖(1-L) x‖^2 ≤ (leak P L*‖x‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (leak_bound hx L) 2
  have hh := pow_le_pow_left₀ (sq_nonneg _) hi 2
  have hm : 0 ≤ leak P L := norm_nonneg _
  suffices hh0 : ‖(1-P) (L x)‖^2 ≤ (leak P L * ‖L x‖)^2 by
    nlinarith only [hh0,show 0 ≤ leak P L * ‖L x‖ by positivity]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  linear_combination hh + ‖L x‖^2 * hj + ‖L x‖^2 * k.pyth x - ‖x‖^2 * h.pyth (L x)

theorem leak_le (h : Projection P) (k : Projection L) (hd : dim P = dim L) :
    leak L P ≤ leak P L := by
  have hn : 0 ≤ leak P L := norm_nonneg _
  apply opNorm_le_bound _ hn
  intro y
  rw [mul_apply_eq_comp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.short y) hn)
  by_cases hs : 1 ≤ leak P L
  · exact (h.perp.short _).trans (le_mul_of_one_le_left (norm_nonneg _) hs)
  have h0 : ∀ x, P x = x → L x = 0 → x = 0 := by
    intro x hx hl
    have hh := leak_bound hx L
    rw [sub_apply,one_apply_eq_self,hl,sub_zero] at hh
    by_contra ht
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr ht) (lt_of_not_ge hs)).not_ge hh
  obtain ⟨x,hx,hl⟩ := (incident h h0).2 hd _ (k.idem y)
  rw [← hl]
  exact angular h k hx

theorem leak_sym (h : Projection P) (k : Projection L) (hd : dim P = dim L) :
    leak L P = leak P L := (leak_le h k hd).antisymm (leak_le k h hd.symm)

theorem leak_perp (h : Projection P) (k : Projection L) (hd : dim P = dim L)
    (hx : P x = 0) : ‖L x‖ ≤ leak P L * ‖x‖ := by
  have hb := (L*(1-P)).le_opNorm x
  rw [mul_apply_eq_comp,sub_apply,one_apply_eq_self,hx,sub_zero,← norm_star (L*(1-P)),star_mul,
    star_sub,star_one,h.sym,k.sym] at hb
  rw [← leak_sym h k hd]
  exact hb

end GHUX.Envelope
