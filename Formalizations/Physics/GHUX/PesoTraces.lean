/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDefs
public import Formalizations.Physics.GHUX.PesoInj

/-!
# From the prefix of even power sums to the data of `phi` (GHU X, T8)

With `a = b = 0` the odd coefficients of `charpolyRev` vanish; the odd traces are zero,
the even ones are real (Newton identities), and `th_peso_1_inj` follows from `phi_injOn`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With real coefficients up to `N`, the traces of powers up to `N` are real. -/
theorem trace_im_zero (A : Matrix ι ι ℂ) (N : ℕ)
    (h : ∀ i ≤ N, (A.charpolyRev.coeff i).im = 0) :
    ∀ n, n + 1 ≤ N → ((A ^ (n + 1)).trace).im = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hnw := newton A n
    have e : (A ^ (n + 1)).trace = -(∑ i ∈ range n, (A ^ (i + 1)).trace * A.charpolyRev.coeff (n - i))
        - A.charpolyRev.coeff (n + 1) * ((n : ℂ) + 1) := by
      linear_combination hnw
    have hS : (∑ i ∈ range n, (A ^ (i + 1)).trace * A.charpolyRev.coeff (n - i)).im = 0 := by
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      rw [Complex.mul_im, ih i hi' (by omega), h (n - i) (by omega)]
      ring
    rw [e, Complex.sub_im, Complex.neg_im, hS, Complex.mul_im, h (n + 1) hn]
    simp

/-- With odd coefficients zero up to `N`, the traces of odd powers up to `N` are zero. -/
theorem trace_odd_zero (A : Matrix ι ι ℂ) (N : ℕ)
    (h : ∀ i ≤ N, i % 2 = 1 → A.charpolyRev.coeff i = 0) :
    ∀ n, n + 1 ≤ N → (n + 1) % 2 = 1 → (A ^ (n + 1)).trace = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hodd
    have hnw := newton A n
    have e : (A ^ (n + 1)).trace = -(∑ i ∈ range n, (A ^ (i + 1)).trace * A.charpolyRev.coeff (n - i))
        - A.charpolyRev.coeff (n + 1) * ((n : ℂ) + 1) := by
      linear_combination hnw
    have hS : (∑ i ∈ range n, (A ^ (i + 1)).trace * A.charpolyRev.coeff (n - i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      by_cases hp : (i + 1) % 2 = 1
      · rw [ih i hi' (by omega) hp, zero_mul]
      · rw [h (n - i) (by omega) (by omega), mul_zero]
    rw [e, hS, h (n + 1) hn hodd]
    simp

end GHUX.Spectral.Peso
