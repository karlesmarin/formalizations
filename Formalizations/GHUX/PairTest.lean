/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# GHU X: single-strip bound for a PPT two-arm state

Let rho be a positive semidefinite trace-one operator on two arms with index set iota, whose partial
transpose on the second arm is also positive semidefinite, and let w be weights with 0 <= w k <= w
o. For a strip (i, o), put u = |rho_{ii,oo}| and p = (1 + sqrt(1 - 4u)) / 2. Then u <= 1/4 and the
constant coincidence term, the sum over k, l of w_k w_l rho_{kl,kl}, is at most (p w_o + (1 - p)
w_i)^2. Only this first bound is formalized; its optimality, the multi-strip inequality and the
violation by the two filters are not.

## Main results

* `GHUX.PairTest.single_strip`: for a PPT trace-one state, u <= 1/4 and the coincidence term is at most (p w_o + (1-p) w_i)^2
* `GHUX.PairTest.minor_sq_le`: a 2x2 principal minor of a positive semidefinite matrix: |M a b|^2 <= Re(M a a) Re(M b b)

## References

* C. Marín, *Neutrino Masses and Majorana Phases in a Five-Site Inverse Seesaw*, Zenodo (2026), doi:10.5281/zenodo.25189922, `prop:testpar`.
-/

@[expose] public section

open scoped ComplexOrder
open Matrix

namespace GHUX.PairTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial transpose on the second arm: `ρ^Γ_{(a,b),(c,d)} = ρ_{(a,d),(c,b)}`. -/
def partialTranspose (ρ : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun x y => ρ (x.1, y.2) (y.1, x.2)

/-- Population `P_{kl} = ρ_{kl,kl}`. -/
def pop (ρ : Matrix (ι × ι) (ι × ι) ℂ) (k l : ι) : ℝ := (ρ (k, l) (k, l)).re

/-- The constant term of the coincidence rate, `R̄ = ∑_{kl} w_k w_l P_{kl}`. -/
def coincidence (w : ι → ℝ) (ρ : Matrix (ι × ι) (ι × ι) ℂ) : ℝ :=
  ∑ k, ∑ l, w k * w l * pop ρ k l

/-- The root `p = (1 + √(1 - 4u)) / 2`. -/
noncomputable def stripP (u : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * u)) / 2

theorem minor_sq_le {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (a b : n) :
    ‖M a b‖ ^ 2 ≤ (M a a).re * (M b b).re := by
  have h := (hM.submatrix ![a, b]).det_nonneg
  rw [Matrix.det_fin_two] at h
  have hba : M b a = star (M a b) := (hM.1.apply b a).symm
  have haa := Complex.nonneg_iff.mp (hM.diag_nonneg (i := a))
  have hre := (Complex.nonneg_iff.mp h).1
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hba] at hre
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    haa.2.symm] at hre
  nlinarith [hre]

omit [Fintype ι] [DecidableEq ι] in
theorem pop_nonneg {ρ : Matrix (ι × ι) (ι × ι) ℂ} (hρ : ρ.PosSemidef) (k l : ι) :
    0 ≤ pop ρ k l :=
  (Complex.nonneg_iff.mp hρ.diag_nonneg).1

omit [DecidableEq ι] in
theorem sum_pop {ρ : Matrix (ι × ι) (ι × ι) ℂ} (htr : ρ.trace = 1) :
    ∑ k, ∑ l, pop ρ k l = 1 := by
  have h := congrArg Complex.re htr
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type] at h
  simpa [pop, Matrix.diag] using h

theorem real_core (a b c d u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hab : u ^ 2 ≤ a * b) (hcd : u ^ 2 ≤ c * d)
    (hs : a + b + c + d ≤ 1) :
    4 * u ≤ 1 ∧ (1 - stripP u) ^ 2 ≤ c ∧ 2 * u ≤ a + b ∧ stripP u * (1 - stripP u) = u := by
  have h1 : 2 * u ≤ a + b := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (a - b), mul_self_nonneg (a + b)]
  have h2 : 2 * u ≤ c + d := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (c - d), mul_self_nonneg (c + d)]
  have h4 : 4 * u ≤ 1 := by linarith
  have hs0 : 0 ≤ 1 - 4 * u := by linarith
  set s := Real.sqrt (1 - 4 * u) with hsdef
  have hs2 : s ^ 2 = 1 - 4 * u := Real.sq_sqrt hs0
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ 1 := by nlinarith
  have hp : stripP u = (1 + s) / 2 := rfl
  have hq : 1 - (1 + s) / 2 = (1 - s) / 2 := by ring
  refine ⟨h4, ?_, h1, ?_⟩
  swap
  · rw [hp, hq]
    linear_combination (-1 / 4) * hs2
  rw [hp, hq]
  have hd' : d ≤ 1 - 2 * u - c := by linarith
  have hcd' : u ^ 2 ≤ c * (1 - 2 * u - c) := by nlinarith
  by_contra hlt
  push Not at hlt
  have hq2 : ((1 - s) / 2) ^ 2 ≤ ((1 + s) / 2) ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (lt_of_lt_of_le hlt hq2))]

theorem id_aux (p wo wi : ℝ) :
    wo ^ 2 - (p * wo + (1 - p) * wi) ^ 2 =
      wo * (wo - wi) * (2 * (p * (1 - p))) + (wo ^ 2 - wi ^ 2) * (1 - p) ^ 2 := by
  ring

theorem single_strip(ρ : Matrix (ι × ι) (ι × ι) ℂ) (hρ : ρ.PosSemidef)
    (hΓ : (partialTranspose ρ).PosSemidef) (htr : ρ.trace = 1)
    (w : ι → ℝ) (o i : ι) (hio : i ≠ o) (hw0 : ∀ k, 0 ≤ w k) (hwo : ∀ k, w k ≤ w o) :
    ‖ρ (i, i) (o, o)‖ ≤ 1 / 4 ∧
      coincidence w ρ ≤
        (stripP ‖ρ (i, i) (o, o)‖ * w o + (1 - stripP ‖ρ (i, i) (o, o)‖) * w i) ^ 2 := by
  set u := ‖ρ (i, i) (o, o)‖ with hu
  have hP := fun k l => pop_nonneg hρ k l
  have hz1 : u ^ 2 ≤ pop ρ i i * pop ρ o o := by
    simpa [pop, hu] using minor_sq_le hρ (i, i) (o, o)
  have hz2 : u ^ 2 ≤ pop ρ i o * pop ρ o i := by
    have h := minor_sq_le hΓ (i, o) (o, i)
    simpa [pop, hu, partialTranspose] using h
  have hsum : ∑ x : ι × ι, pop ρ x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact sum_pop htr
  have hne1 : (i, o) ≠ (o, i) := by simp [hio, hio.symm]
  have hne2 : (i, o) ≠ (i, i) := by simp [hio.symm]
  have hne3 : (i, o) ≠ (o, o) := by simp [hio]
  have hne4 : (o, i) ≠ (i, i) := by simp [hio.symm]
  have hne5 : (o, i) ≠ (o, o) := by simp [hio]
  have hne6 : (i, i) ≠ (o, o) := by simp [hio]
  have hsub : ∑ x ∈ ({(i, o), (o, i), (i, i), (o, o)} : Finset (ι × ι)), pop ρ x.1 x.2 ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => hP x.1 x.2)
  rw [Finset.sum_insert (by simp [hne1, hne2, hne3]), Finset.sum_insert (by simp [hne4, hne5]),
    Finset.sum_insert (by simp [hne6]), Finset.sum_singleton] at hsub
  obtain ⟨h4, hq, h1, hup⟩ := real_core (pop ρ i o) (pop ρ o i) (pop ρ i i) (pop ρ o o) u
    (hP _ _) (hP _ _) (hP _ _) (hP _ _) (norm_nonneg _) hz2 hz1 (by linarith)
  refine ⟨by linarith, ?_⟩
  have hcoin : coincidence w ρ = ∑ x : ι × ι, w x.1 * w x.2 * pop ρ x.1 x.2 := by
    rw [coincidence, Fintype.sum_prod_type]
  have hres : w o ^ 2 - coincidence w ρ =
      ∑ x : ι × ι, (w o ^ 2 - w x.1 * w x.2) * pop ρ x.1 x.2 := by
    calc w o ^ 2 - coincidence w ρ
        = w o ^ 2 * (∑ x : ι × ι, pop ρ x.1 x.2) -
          ∑ x : ι × ι, w x.1 * w x.2 * pop ρ x.1 x.2 := by rw [hsum, mul_one, hcoin]
      _ = ∑ x : ι × ι, (w o ^ 2 - w x.1 * w x.2) * pop ρ x.1 x.2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hg : ∀ x : ι × ι, 0 ≤ (w o ^ 2 - w x.1 * w x.2) * pop ρ x.1 x.2 := by
    intro x
    have : w x.1 * w x.2 ≤ w o ^ 2 := by
      rw [sq]
      exact mul_le_mul (hwo _) (hwo _) (hw0 _) ((hw0 _).trans (hwo o))
    exact mul_nonneg (by linarith) (hP _ _)
  have hlow : ∑ x ∈ ({(i, o), (o, i), (i, i), (o, o)} : Finset (ι × ι)),
      (w o ^ 2 - w x.1 * w x.2) * pop ρ x.1 x.2 ≤ w o ^ 2 - coincidence w ρ := by
    rw [hres]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hg x)
  rw [Finset.sum_insert (by simp [hne1, hne2, hne3]), Finset.sum_insert (by simp [hne4, hne5]),
    Finset.sum_insert (by simp [hne6]), Finset.sum_singleton] at hlow
  simp only at hlow
  have hoo : 0 ≤ (w o ^ 2 - w o * w o) * pop ρ o o := hg (o, o)
  have hwi := hw0 i
  have hwio := hwo i
  have hcoef : 0 ≤ w o * (w o - w i) := mul_nonneg ((hw0 o)) (by linarith)
  have hcoef2 : 0 ≤ w o ^ 2 - w i ^ 2 := by nlinarith
  have e1 : w o * (w o - w i) * (2 * u) ≤ w o * (w o - w i) * (pop ρ i o + pop ρ o i) :=
    mul_le_mul_of_nonneg_left h1 hcoef
  have e2 : (w o ^ 2 - w i ^ 2) * (1 - stripP u) ^ 2 ≤ (w o ^ 2 - w i ^ 2) * pop ρ i i :=
    mul_le_mul_of_nonneg_left hq hcoef2
  have hid : w o ^ 2 - (stripP u * w o + (1 - stripP u) * w i) ^ 2 =
      w o * (w o - w i) * (2 * u) + (w o ^ 2 - w i ^ 2) * (1 - stripP u) ^ 2 := by
    have h := id_aux (stripP u) (w o) (w i)
    rwa [hup] at h
  nlinarith [hlow, hoo, e1, e2, hid]

end GHUX.PairTest
