/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Transformers: obstruction to the cosine-sum inference of the Pade exponent

The ratio of logarithms log r/log(1/r) equals -1 for r > 0, r != 1, and the Pade candidate
(2-z)/(2+z) exceeds -1 for z > 0, so they differ; a finite cosine sum (1/m) sum_{i<K} cos(d w_i) can
be negative (one term, phase pi), hence is not automatically a nonnegative normalised distribution.

## Main results

* `TransformersLerchPade.log_ratio`: log r/log(1/r) = -1
* `TransformersLerchPade.pade_gt`: -1 < (2-z)/(2+z) for z > 0
* `TransformersLerchPade.log_ratio_ne_pade`: the ratio of logarithms differs from the Pade exponent
* `TransformersLerchPade.cosSum_neg`: a finite cosine sum can be negative

## References

* C. Marin, Transformers attend, part I (blueprint transformers-attend-I-full), Proposition prop:lerch_pade (obstruction to the proposed cosine-sum inference).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TransformersLerchPade

/-- The finite cosine sum `S_K(d) = (1/m) ∑_{i<K} cos(d ω_i)`. -/
noncomputable def cosSum (m K : ℕ) (ω : ℕ → ℝ) (d : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i ∈ Finset.range K, Real.cos (d * ω i)

/-- `log r / log (1/r) = -1` for `r > 0`, `r ≠ 1`. -/
theorem log_ratio {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) : Real.log r / Real.log (1 / r) = -1 := by
  have h : Real.log r ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.1 h0 with h | h | h <;> [exact hr.ne' h; exact hr1 h; linarith]
  rw [one_div, Real.log_inv, div_neg, div_self h]

/-- The Padé candidate exceeds `-1` for `z > 0`. -/
theorem pade_gt {z : ℝ} (hz : 0 < z) : -1 < (2 - z) / (2 + z) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- The ratio of logarithms cannot supply the Padé exponent. -/
theorem log_ratio_ne_pade {r z : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hz : 0 < z) :
    Real.log r / Real.log (1 / r) ≠ (2 - z) / (2 + z) := by
  rw [log_ratio hr hr1]
  exact (pade_gt hz).ne

/-- A finite cosine sum is not automatically nonnegative: for every `m ≥ 1` a one-term sum with
phase `π` is negative. -/
theorem cosSum_neg {m : ℕ} (hm : 1 ≤ m) : ∃ (ω : ℕ → ℝ) (d : ℝ), cosSum m 1 ω d < 0 := by
  refine ⟨fun _ => 1, Real.pi, ?_⟩
  unfold cosSum
  simp only [Finset.sum_range_one, mul_one, Real.cos_pi]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have : 0 < 1 / (m : ℝ) := by positivity
  nlinarith

end TransformersLerchPade
