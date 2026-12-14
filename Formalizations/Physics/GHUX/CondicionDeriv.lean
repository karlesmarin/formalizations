/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Lower bound for the derivative of a product of separated linear factors (GHU X, T7)

For `P = ∏ i, (X - C (x i))` with roots `x i` separated by `g` and bounded by `B`, the derivative
satisfies `(g/2)^12 / 2 ≤ |P'(t)|` in a neighborhood of radius `ρ` of each root (`ρ` sufficiently
small). It is the hypothesis `κ ≤ |P'|` of `GHUX.General.exists_roots_perturb_sorted`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Polynomial Finset

namespace GHUX.Condicion

theorem deriv_lower (x : Fin 13 → ℝ) {g B ρ : ℝ} (hg : 0 < g)
    (hsep : ∀ i j, i ≠ j → g ≤ |x i - x j|) (hB : ∀ i, |x i| ≤ B)
    (hρ0 : 0 ≤ ρ) (hρg : ρ ≤ g / 2) (hρ1 : ρ ≤ 1)
    (hsmall : ρ * (12 * (2 * B + 1) ^ 11) ≤ (g / 2) ^ 12 / 2) (j : Fin 13) {t : ℝ}
    (ht : |t - x j| ≤ ρ) :
    (g / 2) ^ 12 / 2 ≤ |(∏ i : Fin 13, (X - C (x i))).derivative.eval t| := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (X - C (x i))) (Finset.mem_univ j)]
  set Qj : ℝ[X] := ∏ i ∈ Finset.univ.erase j, (X - C (x i)) with hQ
  have hd : derivative ((X - C (x j)) * Qj) = Qj + (X - C (x j)) * derivative Qj := by
    rw [derivative_mul]; simp
  rw [hd, eval_add, eval_mul]
  -- lower bound of |Qj t|
  have hlow : (g / 2) ^ 12 ≤ |Qj.eval t| := by
    rw [hQ, eval_prod, Finset.abs_prod]
    have h := Finset.prod_le_prod₀ (s := Finset.univ.erase j) (f := fun _ => g / 2)
      (g := fun i => |eval t (X - C (x i))|) (fun i _ => by positivity) (fun i hi => by
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp only [eval_sub, eval_X, eval_C]
        have h1 := hsep j i (Ne.symm hij)
        have h2 := abs_sub_abs_le_abs_sub (x j - x i) (x j - t)
        have h3 : |x j - t| = |t - x j| := abs_sub_comm _ _
        have h4 : x j - x i - (x j - t) = t - x i := by ring
        rw [h4, h3] at h2
        linarith)
    have hc : (Finset.univ.erase j).card = 12 := by simp
    rwa [Finset.prod_const, hc] at h
  -- upper bound of |Qj' t|
  have hup : |(derivative Qj).eval t| ≤ 12 * (2 * B + 1) ^ 11 := by
    rw [hQ, derivative_prod_finset, eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ a ∈ Finset.univ.erase j,
        |eval t ((∏ b ∈ (Finset.univ.erase j).erase a, (X - C (x b))) *
          derivative (X - C (x a)))| ≤ (2 * B + 1) ^ 11 := by
      intro a ha
      rw [eval_mul, abs_mul, eval_prod]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, abs_one, mul_one]
      rw [Finset.abs_prod]
      have h := Finset.prod_le_prod₀ (s := (Finset.univ.erase j).erase a)
        (f := fun b => |eval t (X - C (x b))|) (g := fun _ => 2 * B + 1)
        (fun b _ => abs_nonneg _) (fun b _ => by
          simp only [eval_sub, eval_X, eval_C]
          have h1 := abs_sub (t - x j) (x b - x j)
          have h2 : t - x j - (x b - x j) = t - x b := by ring
          have h3 : |x b - x j| ≤ 2 * B := by
            have := abs_sub (x b) (x j)
            linarith [hB b, hB j]
          rw [h2] at h1
          linarith)
      have hc : ((Finset.univ.erase j).erase a).card = 11 := by
        rw [Finset.card_erase_of_mem ha]; simp
      rwa [Finset.prod_const, hc] at h
    have hs := Finset.sum_le_sum this
    have hc : (Finset.univ.erase j).card = 12 := by simp
    simp only [Finset.sum_const, hc, nsmul_eq_mul] at hs
    push_cast at hs
    exact hs
  have hxj : |eval t (X - C (x j))| ≤ ρ := by simpa using ht
  have h5 : |eval t (X - C (x j)) * (derivative Qj).eval t| ≤ ρ * (12 * (2 * B + 1) ^ 11) := by
    rw [abs_mul]
    exact mul_le_mul hxj hup (abs_nonneg _) hρ0
  have h6 := abs_sub_abs_le_abs_sub (Qj.eval t)
    (-(eval t (X - C (x j)) * (derivative Qj).eval t))
  rw [abs_neg, sub_neg_eq_add] at h6
  linarith

end GHUX.Condicion
