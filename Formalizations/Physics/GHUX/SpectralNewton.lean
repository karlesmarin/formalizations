/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Directions

/-!
# Newton identities with scale

The derivative of the characteristic series, as published in this repository, is used to compare
prefixes of traces and coefficients without computing roots. The matrices are not required to be
Hermitian or invertible.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
open PowerSeries Finset
open scoped PowerSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem newton (A : Matrix ι ι ℂ) (n : ℕ) :
    A.charpolyRev.coeff (n+1)*((n:ℂ)+1) =
      -(∑ i ∈ range n, (A^(i+1)).trace * A.charpolyRev.coeff (n-i)) -
      (A^(n+1)).trace := by
  let F : ℂ⟦X⟧ := A.charpolyRev
  let S : ℂ⟦X⟧ := mk fun i => (A^(i+1)).trace
  have H : d⁄dX F = -(S*F) := by
    rw [mul_comm,← neg_mul]; exact Matrix.derivative_coe_charpolyRev A
  have hs := congrArg (coeff n) H
  have h₀ : A.charpolyRev.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
  rw [coeff_derivative,map_neg,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ] at hs
  simpa only [F,S,Polynomial.coeff_coe,coeff_mk,Nat.sub_self,h₀,mul_one,neg_add,sub_eq_add_neg,
    mul_comm ((n:ℂ)+1)] using hs

theorem scale_coeff (A : Matrix ι ι ℂ) (c : ℂ) (n : ℕ) :
    (c • A).charpolyRev.coeff n = c^n * A.charpolyRev.coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
      rw [mul_assoc (c^(n+1)),newton,newton,mul_sub,mul_neg,Finset.mul_sum]
      congr 2
      · apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [ih (n-i) (by omega),smul_pow,Matrix.trace_smul,smul_eq_mul]
        conv => rhs; lhs; rw [show n+1 = (i+1)+(n-i) by omega,pow_add]
        ring
      · rw [smul_pow,Matrix.trace_smul,smul_eq_mul]

def Traces (A B : Matrix ι ι ℂ) (n : ℕ) : Prop :=
  ∀ i < n, (A^(i+1)).trace = (B^(i+1)).trace

theorem newton_iff (A B : Matrix ι ι ℂ) (n : ℕ) :
    Traces A B n ↔ ∀ i ≤ n, A.charpolyRev.coeff i = B.charpolyRev.coeff i := by
  induction n with
  | zero =>
    simp [Traces,Polynomial.coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
  | succ n ih =>
    have step (ht : Traces A B n) :
        A.charpolyRev.coeff (n+1) = B.charpolyRev.coeff (n+1) ↔
        (A^(n+1)).trace = (B^(n+1)).trace := by
      have hh : ∑ i ∈ range n, (A^(i+1)).trace * A.charpolyRev.coeff (n-i) =
          ∑ i ∈ range n, (B^(i+1)).trace * B.charpolyRev.coeff (n-i) := by
        apply sum_congr rfl
        intro i hi
        rw [ht i (mem_range.mp hi),ih.mp ht _ (Nat.sub_le _ _)]
      rw [← mul_left_inj' (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n),
        newton,newton,hh]
      exact sub_right_inj
    constructor
    · intro h i hi
      have ht : Traces A B n := fun i hi => h i (by omega)
      rcases eq_or_lt_of_le hi with rfl|hlt
      · exact (step ht).mpr (h n (by omega))
      · exact ih.mp ht _ (by omega)
    · intro h i hi
      have ht := ih.mpr fun j hj => h j (by omega)
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
      · exact (step ht).mp (h _ le_rfl)
      · exact ht i hlt

end GHUX.Spectral
