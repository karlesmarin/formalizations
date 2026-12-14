/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination
public import Formalizations.Dynamics.Ducci.DucciIIICocycle

/-!
# Ducci III: the mixture of a geometric recurrence over a ball

If `A ^ f = 1` and `ω ^ f = 1`, the sum `M₀ = ∑ ω ^ (f - 1 - i) A ^ i` satisfies `A M₀ = ω M₀` and
`M₀ ^ 2 = f ω ^ (f - 1) M₀`. If a real sequence `P` satisfies
`P (m + 2) - P (m + 1) = ℓ ^ (-ρ) (P (m + 1) - P m)` for `m ≥ m₀`, the mixture
`∑ (1 - 1/ℓ) ℓ ^ (-i) P (m₀ + i)` over the ball equals
`P m₀ + (ℓ ^ (-1) / (1 - ℓ ^ (-(ρ + 1)))) (P (m₀ + 1) - P m₀)`. The `ℓ`-adic derivation of the
recurrence itself is not formalized here.

## Main results

* `DucciIIIRecurrence.row_eigen`: `A M₀ = ω M₀` and `M₀ ^ 2 = f ω ^ (f - 1) M₀`
* `DucciIIIRecurrence.weights_hasSum`: the weights `(1 - 1/ℓ) ℓ ^ (-i)` add up to one
* `DucciIIIRecurrence.mix_hasSum`: the mixture formula for a ratio `c` in `[0, 1]`
* `DucciIIIRecurrence.mix_rho`: the mixture formula with ratio `ℓ ^ (-ρ)`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Lemma `lem:recurrence`.
-/

@[expose] public section

namespace DucciIIIRecurrence

open DucciIIICocycle

section Algebra

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- Algebraic side of `lem:recurrence`: `A M₀ = ω M₀` and `M₀² = f ω^(f-1) M₀`. -/
theorem row_eigen {A : S} {ω : R} {f : ℕ} (hA : A ^ f = 1) (hω : ω ^ f = 1) :
    A * M A ω f = ω • M A ω f ∧ (M A ω f) ^ 2 = ((f : R) * ω ^ (f - 1)) • M A ω f :=
  ⟨eigen hA hω, projector hA hω⟩

end Algebra

section Series

/-- The geometric weights add up to one. -/
theorem weights_hasSum {ℓ : ℝ} (hℓ : 1 < ℓ) :
    HasSum (fun i : ℕ => (1 - 1 / ℓ) * (1 / ℓ) ^ i) 1 := by
  have hq0 : 0 < 1 / ℓ := by positivity
  have hq1 : 1 / ℓ < 1 := by rw [div_lt_one (by linarith)]; exact hℓ
  have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (1 - 1 / ℓ)
  rwa [mul_inv_cancel₀ (by linarith)] at this

private theorem sum_geom {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    HasSum (fun i : ℕ => q ^ i * ∑ j ∈ Finset.range i, c ^ j) (q / ((1 - q) * (1 - q * c))) := by
  have hqc : q * c < 1 := by nlinarith
  have hqc0 : 0 ≤ q * c := by positivity
  rcases hc1.lt_or_eq with hc | rfl
  · have h1 := hasSum_geometric_of_lt_one hq0.le hq1
    have h2 := hasSum_geometric_of_lt_one hqc0 hqc
    have h3 := (h1.sub h2).mul_left (1 / (1 - c))
    convert h3 using 1
    · funext i
      rw [geom_sum_eq hc.ne, mul_pow]
      field_simp [sub_ne_zero.mpr hc.ne, show 1 - c ≠ 0 by linarith]
      ring
    · have h1q : 1 - q ≠ 0 := by linarith
      have h1c : 1 - c ≠ 0 := by linarith
      have h1qc : 1 - q * c ≠ 0 := by linarith
      field_simp
      ring
  · have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := q)
      (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1)
    convert h.mul_left 1 using 1
    · funext i
      simp [mul_comm]
    · have h1q : 1 - q ≠ 0 := by linarith
      field_simp

/-- Formula `eq:mix` for a general ratio `c ∈ [0,1]`: with `q = 1/ℓ` the weights are
`(1 - q) q^i` and the recurrence is `P (m+2) - P (m+1) = c (P (m+1) - P m)` for `m ≥ m₀`. -/
theorem mix_hasSum {ℓ c : ℝ} (hℓ : 1 < ℓ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (P : ℕ → ℝ) (m₀ : ℕ)
    (hrec : ∀ m ≥ m₀, P (m + 2) - P (m + 1) = c * (P (m + 1) - P m)) :
    HasSum (fun i : ℕ => (1 - 1 / ℓ) * (1 / ℓ) ^ i * P (m₀ + i))
      (P m₀ + (1 / ℓ) / (1 - (1 / ℓ) * c) * (P (m₀ + 1) - P m₀)) := by
  set q := 1 / ℓ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by linarith)]; exact hℓ
  set d := P (m₀ + 1) - P m₀ with hd
  have hstep : ∀ i : ℕ, P (m₀ + i + 1) - P (m₀ + i) = c ^ i * d := by
    intro i
    induction i with
    | zero => simp [hd]
    | succ i ih =>
      have := hrec (m₀ + i) (by omega)
      rw [show m₀ + (i + 1) + 1 = m₀ + i + 2 by ring, show m₀ + (i + 1) = m₀ + i + 1 by ring,
        this, ih, pow_succ]
      ring
  have hP : ∀ i : ℕ, P (m₀ + i) = P m₀ + d * ∑ j ∈ Finset.range i, c ^ j := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have h1 := hstep i
      rw [show m₀ + (i + 1) = m₀ + i + 1 from rfl]
      linear_combination ih + h1
  have hw := (weights_hasSum hℓ).mul_right (P m₀)
  have hs := (sum_geom hq0 hq1 hc0 hc1).mul_left ((1 - q) * d)
  have hsum := hw.add hs
  convert hsum using 1
  · funext i
    rw [hP i]
    ring
  · have h1q : 1 - q ≠ 0 := by linarith
    have h1qc : 1 - q * c ≠ 0 := by nlinarith
    field_simp

/-- Formula `eq:mix` with `c = ℓ^(-ρ)`: the mixture over the ball is
`P m₀ + (ℓ^(-1) / (1 - ℓ^(-(ρ+1)))) (P (m₀+1) - P m₀)`. -/
theorem mix_rho {ℓ : ℝ} (hℓ : 1 < ℓ) (ρ : ℕ) (P : ℕ → ℝ) (m₀ : ℕ)
    (hrec : ∀ m ≥ m₀, P (m + 2) - P (m + 1) = (1 / ℓ) ^ ρ * (P (m + 1) - P m)) :
    HasSum (fun i : ℕ => (1 - 1 / ℓ) * (1 / ℓ) ^ i * P (m₀ + i))
      (P m₀ + (1 / ℓ) / (1 - (1 / ℓ) ^ (ρ + 1)) * (P (m₀ + 1) - P m₀)) := by
  have hq0 : 0 < 1 / ℓ := by positivity
  have hq1 : 1 / ℓ < 1 := by rw [div_lt_one (by linarith)]; exact hℓ
  have := mix_hasSum hℓ (pow_nonneg hq0.le ρ) (pow_le_one₀ hq0.le hq1.le) P m₀ hrec
  rwa [← pow_succ'] at this

end Series

end DucciIIIRecurrence
