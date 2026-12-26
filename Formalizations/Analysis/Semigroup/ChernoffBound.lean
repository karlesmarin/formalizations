/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Chernoff's `√n` estimate

For a linear contraction `Q` of a real Banach space, `‖exp (n (Q - 1)) x - Q ^ n x‖ ≤ √n ‖Q x - x‖`.
The proof bounds `|k - n|` by `(√n + (k - n)² / √n) / 2` and uses the variance of the Poisson
weights `e^(-n) n^k / k!`, which is `n`. This is the classical estimate behind product formulas for
operator semigroups; the product formula itself is not here.

## Main results

* `Chernoff.norm_exp_sub_pow_le`: Chernoff's estimate

## References

* P. R. Chernoff, *Note on product formulas for operator semigroups*, J. Funct. Anal. 2 (1968)
  238–242.
-/

@[expose] public section

open NormedSpace Filter Topology
open scoped Nat

namespace Chernoff

lemma _root_.HasSum.of_fun_eq {F : Type*} [AddCommMonoid F] [TopologicalSpace F] {f g : ℕ → F}
    {a : F} (h : HasSum f a) (e : ∀ k, g k = f k) : HasSum g a := by
  rwa [show g = f from funext e]

/-- Poisson weights: total mass. -/
lemma hasSum_weight (r : ℝ) : HasSum (fun k : ℕ => r ^ k / k !) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact expSeries_div_hasSum_exp r

/-- Poisson weights: first moment. -/
lemma hasSum_first (r : ℝ) : HasSum (fun k : ℕ => r ^ k / k ! * k) (r * Real.exp r) := by
  have h : HasSum (fun k : ℕ => r ^ (k + 1) / (k + 1)! * ((k + 1 : ℕ) : ℝ)) (r * Real.exp r) := by
    refine ((hasSum_weight r).mul_left r).of_fun_eq fun k => ?_
    have : (k ! : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  simpa using (hasSum_nat_add_iff' (f := fun k : ℕ => r ^ k / k ! * (k : ℝ)) 1).1 (by simpa using h)

/-- Poisson weights: second factorial moment. -/
lemma hasSum_second (r : ℝ) :
    HasSum (fun k : ℕ => r ^ k / k ! * (k * (k - 1))) (r ^ 2 * Real.exp r) := by
  have h : HasSum (fun k : ℕ => r ^ (k + 1) / (k + 1)! * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)))
      (r ^ 2 * Real.exp r) := by
    have := (hasSum_first r).mul_left r
    rw [← mul_assoc, ← sq] at this
    refine this.of_fun_eq fun k => ?_
    have : (k ! : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  simpa using (hasSum_nat_add_iff' (f := fun k : ℕ => r ^ k / k ! * ((k : ℝ) * (k - 1))) 1).1
    (by simpa using h)

/-- Poisson weights: second moment about `r`, before dividing by `exp r`. -/
lemma hasSum_variance (r : ℝ) :
    HasSum (fun k : ℕ => r ^ k / k ! * (k - r) ^ 2) (r * Real.exp r) := by
  have h := ((hasSum_second r).add ((hasSum_first r).mul_left (1 - 2 * r))).add
    ((hasSum_weight r).mul_left (r ^ 2))
  have e : r ^ 2 * Real.exp r + (1 - 2 * r) * (r * Real.exp r) + r ^ 2 * Real.exp r
      = r * Real.exp r := by ring
  rw [e] at h
  exact h.of_fun_eq fun k => by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_pow_apply_le {Q : E →L[ℝ] E} (hQ : ‖Q‖ ≤ 1) (n : ℕ) (x : E) : ‖(Q ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact ((Q.le_of_opNorm_le hQ _).trans_eq (one_mul _)).trans ih

lemma norm_pow_sub_le {Q : E →L[ℝ] E} (hQ : ‖Q‖ ≤ 1) (n : ℕ) (x : E) :
    ‖(Q ^ n) x - x‖ ≤ n * ‖Q x - x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (Q ^ (n + 1)) x - x = (Q ^ n) (Q x - x) + ((Q ^ n) x - x) := by
      rw [pow_succ, map_sub]
      change (Q ^ n) (Q x) - x = _
      abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_pow_apply_le hQ n _) ih).trans_eq ?_)
    push_cast; ring

/-- Two powers of a contraction. -/
lemma norm_pow_sub_pow_le {Q : E →L[ℝ] E} (hQ : ‖Q‖ ≤ 1) (k n : ℕ) (x : E) :
    ‖(Q ^ k) x - (Q ^ n) x‖ ≤ |(k : ℝ) - n| * ‖Q x - x‖ := by
  have key : ∀ a b : ℕ, a ≤ b → ‖(Q ^ b) x - (Q ^ a) x‖ ≤ ((b : ℝ) - a) * ‖Q x - x‖ := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have e : (Q ^ (a + c)) x - (Q ^ a) x = (Q ^ a) ((Q ^ c) x - x) := by
      rw [pow_add, map_sub]; rfl
    rw [e]
    refine (norm_pow_apply_le hQ a _).trans ((norm_pow_sub_le hQ c x).trans_eq ?_)
    push_cast; ring
  rcases le_total n k with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
    exact key n k h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
    exact key k n h

variable [CompleteSpace E]

lemma hasSum_exp_apply (Q : E →L[ℝ] E) (r : ℝ) (x : E) :
    HasSum (fun k : ℕ => (r ^ k / k !) • (Q ^ k) x) (exp (r • Q) x) := by
  have h := (ContinuousLinearMap.apply ℝ E x).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) (r • Q))
  refine h.of_fun_eq fun k => ?_
  simp only [ContinuousLinearMap.apply_apply, smul_pow, smul_smul, smul_apply]
  congr 1
  rw [div_eq_inv_mul]

/-- **Chernoff's estimate.** -/
theorem norm_exp_sub_pow_le {Q : E →L[ℝ] E} (hQ : ‖Q‖ ≤ 1) (n : ℕ) (x : E) :
    ‖exp ((n : ℝ) • (Q - 1)) x - (Q ^ n) x‖ ≤ √n * ‖Q x - x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  set r : ℝ := (n : ℝ) with hr
  have hr0 : 0 < r := Nat.cast_pos.2 hn
  have hs : 0 < √r := Real.sqrt_pos.2 hr0
  have hsplit : exp (r • (Q - 1)) = Real.exp (-r) • exp (r • Q) := by
    have h1 : r • (Q - 1) = r • Q + algebraMap ℝ (E →L[ℝ] E) (-r) := by
      rw [Algebra.algebraMap_eq_smul_one]; module
    rw [h1, exp_add_of_commute (Algebra.commutes (-r) (r • Q)).symm, ← algebraMap_exp_comm,
      ← Real.exp_eq_exp_ℝ, ← Algebra.commutes, ← Algebra.smul_def]
  have hd : HasSum (fun k : ℕ => (r ^ k / k !) • ((Q ^ k) x - (Q ^ n) x))
      (exp (r • Q) x - Real.exp r • (Q ^ n) x) := by
    refine ((hasSum_exp_apply Q r x).sub ((hasSum_weight r).smul_const ((Q ^ n) x))).of_fun_eq
      fun k => ?_
    rw [smul_sub]
  have hb : HasSum (fun k : ℕ => r ^ k / k ! * ((√r + (k - r) ^ 2 / √r) / 2) * ‖Q x - x‖)
      (Real.exp r * √r * ‖Q x - x‖) := by
    have h := ((((hasSum_weight r).mul_right (√r)).add
      ((hasSum_variance r).mul_right (√r)⁻¹)).mul_right (1 / 2)).mul_right ‖Q x - x‖
    have e : (Real.exp r * √r + r * Real.exp r * (√r)⁻¹) * (1 / 2) = Real.exp r * √r := by
      have : r * (√r)⁻¹ = √r := by rw [← div_eq_mul_inv, Real.div_sqrt]
      linear_combination (Real.exp r / 2) * this
    rw [e] at h
    exact h.of_fun_eq fun k => by ring
  have hle : ‖exp (r • Q) x - Real.exp r • (Q ^ n) x‖ ≤ Real.exp r * √r * ‖Q x - x‖ := by
    refine hd.norm_le_of_bounded hb fun k => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_pow_sub_pow_le hQ k n x).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h2 : 0 ≤ (√r - |(k : ℝ) - r|) ^ 2 / √r := by positivity
    have h3 : (√r - |(k : ℝ) - r|) ^ 2 / √r = √r + ((k : ℝ) - r) ^ 2 / √r - 2 * |(k : ℝ) - r| := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have e : exp (r • (Q - 1)) x - (Q ^ n) x
      = Real.exp (-r) • (exp (r • Q) x - Real.exp r • (Q ^ n) x) := by
    rw [hsplit, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rfl
  rw [e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Chernoff
