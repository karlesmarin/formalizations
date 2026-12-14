/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FarCoefficient
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform error of a divided difference

If the next derivative is bounded, the error with respect to the Taylor coefficient is controlled
by the distance of the farthest node. The nodes may approach each other.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Far

open Set Polynomial
open scoped ContDiff

theorem errorUniform {r δ : ℝ} (hd : 0 ≤ δ) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (x : Fin (n+1) → ℝ)
    (ord : StrictMono x) (bounds : ∀ i, x i ∈ Icc 0 r)
    (derivativeBound : ∀ t ∈ Icc 0 r, |iteratedDeriv (n+1) f t| ≤ δ) :
    |(interpolateAt x f).coeff n - iteratedDeriv n f 0 / (n.factorial : ℝ)| ≤
      δ*r / (n.factorial : ℝ) := by
  have smooth : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
  obtain ⟨t,ht,eq⟩ := meanCoefficient smooth x ord bounds
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have e : (interpolateAt x f).coeff n = iteratedDeriv n f t / (n.factorial : ℝ) := by
    apply (eq_div_iff hn.ne').mpr
    rw [mul_comm]
    exact eq.symm
  rw [e, ← sub_div, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rcases ht.1.eq_or_lt with h | h
  · subst t
    rw [sub_self,abs_zero]
    exact mul_nonneg hd ht.2
  · have c : ContinuousOn (iteratedDeriv n f) (Icc 0 t) := (hf.continuous_iteratedDeriv n (by exact_mod_cast Nat.le_succ n)).continuousOn
    have d := hf.differentiable_iteratedDeriv' n
    obtain ⟨y,hy,ey⟩ := exists_deriv_eq_slope (iteratedDeriv n f) h c d.differentiableOn
    rw [← iteratedDeriv_succ, sub_zero] at ey
    have hy' : y ∈ Icc 0 r := ⟨hy.1.le, hy.2.le.trans ht.2⟩
    have k := derivativeBound y hy'
    rw [ey, abs_div, abs_of_pos h] at k
    exact ((div_le_iff₀ h).mp k).trans (mul_le_mul_of_nonneg_left ht.2 hd)

end GHUX.Far
