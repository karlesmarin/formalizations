/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoThm1

/-!
# Real Newton for the conservative case (GHU X, T8)

With `a = b = 0`, the odd coefficients and the odd traces vanish and the first four
Newton identities become real relations between `data 2k` and `sqSum k`
(`k e_k + Σ_{j=1}^{k} s_j e_{k-j} = 0`, with `e_0 = 1`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (Conservative sqSum powerSum data_coeff)

/-- Newton with real part: `(n+1) e_{n+1} = -Σ_{i<n} T_{i+1} e_{n-i} - T_{n+1}`. -/
theorem newton_re (p : Parameters) (n : ℕ) (hn : n + 1 ≤ 13) :
    ((n : ℝ) + 1) * p.data (n + 1) =
      -(∑ i ∈ Finset.range n, powerSum p (i + 1) * p.data (n - i)) - powerSum p (n + 1) := by
  have h := newton p.physical n
  have hc : ∀ i ≤ 13, p.physical.charpolyRev.coeff i = (p.data i : ℂ) :=
    fun i hi => Parameters.data_coeff p hi
  rw [hc (n + 1) hn, Finset.sum_congr rfl (fun i hi =>
    by rw [hc (n - i) (by omega)])] at h
  have h2 := congrArg Complex.re h
  simpa [Complex.re_sum, powerSum, mul_comm] using h2

theorem newton_real (p : Parameters) (hp : Conservative p) :
    p.data 2 + sqSum p 1 = 0 ∧
    2 * p.data 4 + sqSum p 1 * p.data 2 + sqSum p 2 = 0 ∧
    3 * p.data 6 + sqSum p 1 * p.data 4 + sqSum p 2 * p.data 2 + sqSum p 3 = 0 ∧
    4 * p.data 8 + sqSum p 1 * p.data 6 + sqSum p 2 * p.data 4 + sqSum p 3 * p.data 2
      + sqSum p 4 = 0 := by
  have hcoef : ∀ i ≤ 8, i % 2 = 1 → p.physical.charpolyRev.coeff i = 0 := by
    intro i hi hodd
    rw [Parameters.data_coeff p (by omega)]
    have : p.data i = 0 := by
      apply data_odd_zero p hp
      omega
    simp [this]
  have hT : ∀ n, n + 1 ≤ 8 → (n + 1) % 2 = 1 → (p.physical ^ (n + 1)).trace = 0 :=
    trace_odd_zero p.physical 8 hcoef
  have t1 : powerSum p 1 = 0 := by
    have := hT 0 (by norm_num) (by norm_num)
    simp only [zero_add, pow_one] at this
    simp [powerSum, this]
  have t3 : powerSum p 3 = 0 := by simp [powerSum, hT 2 (by norm_num) (by norm_num)]
  have t5 : powerSum p 5 = 0 := by simp [powerSum, hT 4 (by norm_num) (by norm_num)]
  have t7 : powerSum p 7 = 0 := by simp [powerSum, hT 6 (by norm_num) (by norm_num)]
  have d1 := data_odd_zero p hp 1 (by omega)
  have d3 := data_odd_zero p hp 3 (by omega)
  have d5 := data_odd_zero p hp 5 (by omega)
  have d7 := data_odd_zero p hp 7 (by omega)
  have n1 := newton_re p 1 (by norm_num)
  have n3 := newton_re p 3 (by norm_num)
  have n5 := newton_re p 5 (by norm_num)
  have n7 := newton_re p 7 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at n1 n3 n5 n7
  norm_num [t1, t3, t5, t7, d1, d3, d5, d7] at n1 n3 n5 n7
  simp only [sqSum]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end GHUX.Spectral.Peso
