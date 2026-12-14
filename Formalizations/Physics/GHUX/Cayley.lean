/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Angle

/-!
# Sharp bound for the two Cayley components

The bound 4d(1−d) is proved for vectors preserving the total norm and the norm on the spectral
complement. It is deduced from two real squares, without trigonometric functions. The cases d=0
and the saturated regime d≥1/2 are included.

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

variable [FiniteDimensional ℂ E] {d : ℝ}

private theorem separate (h : Projection P) (k : Projection L)
    (hr : dim P = dim L) (hl : leak P L^2 ≤ d) (hd : d ≤ 1/2) (x : E) :
    ‖(1-P) x‖^2 ≤ 2*d*‖x‖^2 + 2*(1-2*d)*‖(1-L) x‖^2 := by
  have hn := (sq_nonneg _).trans hl
  rcases hn.eq_or_lt with hz | hp
  · subst d
    have hz : (1-P)*L = 0 := by
      apply norm_eq_zero.mp
      change leak L P = 0
      rw [leak_sym h k hr]
      exact sq_eq_zero_iff.mp (hl.antisymm (sq_nonneg _))
    have hh := h.perp.short ((1-L) x)
    have he : (1-P) ((1-L) x) = (1-P) x := by
      change (1-P) (x-L x) = _
      rw [map_sub,← mul_apply_eq_comp (1-P) L,hz]
      simp
    rw [he] at hh
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg ‖(1-L) x‖]
  let v := (1-P) x
  have hv : P v = 0 := by simp [v,h.idem]
  have hlv : ‖L v‖^2 ≤ d * ‖v‖^2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (leak_perp h k hr hv) 2) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  have he : ⟪v,x⟫_ℂ = ⟪v,v⟫_ℂ := by
    change ⟪(1-P) x,x⟫_ℂ = ⟪(1-P) x,(1-P) x⟫_ℂ
    rw [h.perp.pivot,h.perp.flip]
  have hi : ‖v‖^2 ≤ ‖L v‖*‖L x‖ + ‖(1-L) v‖*‖(1-L) x‖ := by
    calc
      _ = ‖⟪v,x⟫_ℂ‖ := by rw [he]; simp [inner_self_eq_norm_sq_to_K]
      _ ≤ _ := by
        rw [k.partition v x]
        exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  have ep : 0 < 1-d := by linarith only [hd]
  have hd0 : 0 ≤ 1-2*d := by linarith only [hd]
  change ‖v‖^2 ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 2*d*(1-d) by positivity)
  linear_combination 4*d*(1-d)*hi + (1-d)*sq_nonneg (‖L v‖-2*d*‖L x‖) +
    d*sq_nonneg (‖(1-L) v‖-2*(1-d)*‖(1-L) x‖) + (1-2*d)*hlv -
    d*k.pyth v - 4*d^2*(1-d)*k.pyth x

theorem attenuation (h : Projection P) (l : Projection L) (k : Projection K)
    (hr : dim P = dim L) (hs : dim P = dim K)
    (hl : leak P L^2 ≤ d) (hk : leak P K^2 ≤ d)
    {a c : E} (hx : P x = x) (hi : ‖a‖^2 + ‖c‖^2 = ‖x‖^2)
    (hj : ‖(1-L) a‖^2 + ‖(1-K) c‖^2 = ‖(1-L) x‖^2) :
    ‖(1-P) a‖^2 + ‖(1-P) c‖^2 ≤ 4 * min d (1/2) * (1-min d (1/2)) * ‖x‖^2 := by
  rcases le_total d (1/2) with hd|hd
  · rw [min_eq_left hd]
    have hb : ‖(1-L) x‖^2 ≤ d*‖x‖^2 := by
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (leak_bound hx L) 2) ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    have hh : 0 ≤ 1-2*d := by linarith only [hd]
    linear_combination separate h l hr hl hd a + separate h k hs hk hd c +
      2*d*hi + 2*(1-2*d)*hj + 2*(1-2*d)*hb
  · rw [min_eq_right hd]
    linarith only [hi,h.pyth a,h.pyth c,sq_nonneg ‖P a‖,sq_nonneg ‖P c‖]

end GHUX.Envelope
