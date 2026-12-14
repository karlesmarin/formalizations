/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FarWeights

/-!
# Bound for recovering eight moments with far readings

Links the Lagrange weights, the uniform error and the absorption. The bound uses the node
separation only in the factor that multiplies the measurement error. The difference of moments is
controlled by bringing the nodes closer to the origin.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Far

open Set Finset Polynomial
open scoped ContDiff

theorem measuredCoefficient {n : ℕ} (x : Fin (n+1) → ℝ) (inj : Function.Injective x)
    {f : ℝ → ℝ} {e : ℝ} (nonzero : ∀ i, x i ≠ 0)
    (bound : ∀ i, |x i * f (x i)| ≤ e) :
    |(interpolateAt x f).coeff n| ≤ (∑ i, |readingWeight x i|)*e := by
  rw [linearCoefficient x inj]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have ident : f (x i) * (∏ j ∈ univ.erase i, (x i-x j))⁻¹ =
      readingWeight x i * (x i * f (x i)) := by
    unfold readingWeight
    rw [mul_inv]
    field_simp [nonzero i]
  rw [ident, abs_mul]
  exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

theorem eight_window_stability {r ρ d C e : ℝ} {f : ℝ → ℝ}
    (dpos : 0 ≤ d) (cpos : 0 ≤ C) (rpos : 0 ≤ r) (ρpos : 0 ≤ ρ)
    (hf : ContDiff ℝ 8 f)
    (x : (j : Fin 8) → Fin (j.val+1) → ℝ)
    (order : ∀ j, StrictMono (x j))
    (window : ∀ j i, x j i ∈ Ioc 0 r)
    (measurement : ∀ j i, |x j i * f (x j i)| ≤ e)
    (dBound : ∀ j : Fin 8, ∀ t ∈ Icc 0 r, |iteratedDeriv (j.val+1) f t| ≤ ρ*d)
    (inverseBound : d ≤ C * ∑ j : Fin 8,
      |iteratedDeriv j.val f 0 / (j.val.factorial : ℝ)|)
    (small : 8*C*(ρ*r) ≤ 1/2) :
    d ≤ 2*C*(∑ j : Fin 8, ∑ i, |readingWeight (x j) i|)*e := by
  apply absorb dpos cpos
    (fun j => iteratedDeriv j.val f 0 / (j.val.factorial : ℝ))
    (fun j => (interpolateAt (x j) f).coeff j.val) inverseBound _ _ small
  · intro j
    rw [abs_sub_comm]
    have hn (j : Fin 8) : 1 ≤ (j.val.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos j.val
    have hc : ContDiff ℝ (j.val+1 : ℕ) f := hf.of_le (by exact_mod_cast j.isLt)
    have a := errorUniform (mul_nonneg ρpos dpos) hc (x j) (order j)
      (fun i => ⟨(window j i).1.le,(window j i).2⟩) (dBound j)
    exact a.trans (by
      calc
        _ ≤ ρ*d*r := div_le_self (by positivity) (hn j)
        _ = _ := by ring)
  · rw [sum_mul]
    exact sum_le_sum fun j _ => measuredCoefficient (x j) (order j).injective
      (fun i => (window j i).1.ne') (measurement j)

end GHUX.Far
