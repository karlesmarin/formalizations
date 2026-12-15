/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# GHU X: minimal number of extra columns for a unitary completion

Let `M_D`, `M_e` be complex matrices with `g` rows and `G` a real scale, and let
`Z = I - (M_D M_D† + 2 M_e M_e†) / (3 G²)`. If extra columns `B` satisfy
`(M_D M_D† + 2 M_e M_e†) / (3 G²) + B B† = I`, then `Z = B B†` is positive semidefinite and `rank Z`
is at most the number of columns of `B`. Conversely, if `Z` is positive semidefinite there are
exactly `rank Z` columns achieving this. A complex positive semidefinite matrix of rank `k` factors
as `B B†` with `k` columns. The identification of the matrices with the blocks of the physical
Yukawa matrix and the unitary completion of the resulting orthonormal rows are not formalized.

## Main results

* `GHUX.Defect.defect_necessary`: if `(M_D M_D† + 2 M_e M_e†)/(3G²) + B B† = I` then `Z = B B†` is positive semidefinite and `rank Z ≤ k`
* `GHUX.Defect.defect_sufficient`: if `Z` is positive semidefinite there are `rank Z` columns `B` with `(M_D M_D† + 2 M_e M_e†)/(3G²) + B B† = I`
* `GHUX.Defect.complement_eq`: with no extra columns, `(M_D M_D† + 2 M_e M_e†)/(3G²) = I`
* `GHUX.Defect.exists_factor`: a complex positive semidefinite matrix of rank `k` is `B B†` with `B` having `k` columns

## References

* C. Marín, *Neutrino Masses and Majorana Phases in a Five-Site Inverse Seesaw*, Zenodo (2026), doi:10.5281/zenodo.25189922, `pr:defecto`.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace GHUX.Defect

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex positive semidefinite matrix of rank `k` factors as `B Bᴴ` with `B` having `k`
columns. -/
theorem exists_factor {A : Matrix n n ℂ} (hA : A.PosSemidef) {k : ℕ} (hk : A.rank = k) :
    ∃ B : Matrix n (Fin k) ℂ, A = B * Bᴴ := by
  have hH := hA.isHermitian
  set w : n → (n → ℂ) := fun j a =>
    (Real.sqrt (hH.eigenvalues j) : ℂ) * hH.eigenvectorBasis j a with hw
  have hsum : ∀ a b, A a b = ∑ j, w j a * star (w j b) := by
    intro a b
    rw [hH.spectral_theorem]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Unitary.conjStarAlgAut_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, hw]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 := hA.eigenvalues_nonneg j
    have h1 : (Real.sqrt (hH.eigenvalues j) : ℂ) * (Real.sqrt (hH.eigenvalues j) : ℂ) =
        (hH.eigenvalues j : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h0
    linear_combination (-((hH.eigenvectorBasis j).ofLp a *
      (starRingEnd ℂ) ((hH.eigenvectorBasis j).ofLp b))) * h1
  classical
  have hcard : (univ.filter fun j => hH.eigenvalues j ≠ 0).card = k := by
    rw [← hk, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  let e : Fin k ≃ {j // j ∈ univ.filter fun j => hH.eigenvalues j ≠ 0} :=
    ((univ.filter fun j => hH.eigenvalues j ≠ 0).equivFinOfCardEq hcard).symm
  refine ⟨Matrix.of fun a i => w (e i).1 a, ?_⟩
  ext a b
  rw [hsum a b, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Equiv.sum_comp e (fun s => w s.1 a * star (w s.1 b)),
    Finset.sum_coe_sort (univ.filter fun j => hH.eigenvalues j ≠ 0)
      (fun j => w j a * star (w j b))]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
  have hj0 : hH.eigenvalues j = 0 := by simpa using hj
  have : w j = 0 := by
    ext c; simp [hw, hj0]
  simp [this]


section Defect

variable {g : ℕ} {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

/-- The defect matrix `Z = I - (M_D M_D† + 2 M_e M_e†) / (3 G²)`. -/
noncomputable def defect (G : ℝ) (MD : Matrix (Fin g) κ₁ ℂ) (Me : Matrix (Fin g) κ₂ ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  1 - (((3 * G ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (MD * MDᴴ + (2 : ℂ) • (Me * Meᴴ))

/-- If the rows of the unitary completion are orthonormal, with `k` extra columns `B`, then the
defect is `B B†`, hence positive semidefinite of rank at most `k`. -/
theorem defect_necessary (G : ℝ) (MD : Matrix (Fin g) κ₁ ℂ) (Me : Matrix (Fin g) κ₂ ℂ) {k : ℕ}
    (B : Matrix (Fin g) (Fin k) ℂ)
    (h : (((3 * G ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (MD * MDᴴ + (2 : ℂ) • (Me * Meᴴ)) + B * Bᴴ = 1) :
    defect G MD Me = B * Bᴴ ∧ (defect G MD Me).PosSemidef ∧ (defect G MD Me).rank ≤ k := by
  have hZ : defect G MD Me = B * Bᴴ := by
    rw [defect]
    rw [sub_eq_iff_eq_add', ← h]
  refine ⟨hZ, ?_, ?_⟩
  · rw [hZ]; exact Matrix.posSemidef_self_mul_conjTranspose B
  · rw [hZ]
    calc (B * Bᴴ).rank ≤ B.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin k) := Matrix.rank_le_card_width B
      _ = k := Fintype.card_fin k

/-- Conversely, if the defect is positive semidefinite, there are `rank Z` extra columns that
complete the rows to an orthonormal family. -/
theorem defect_sufficient (G : ℝ) (MD : Matrix (Fin g) κ₁ ℂ) (Me : Matrix (Fin g) κ₂ ℂ)
    (hZ : (defect G MD Me).PosSemidef) :
    ∃ B : Matrix (Fin g) (Fin (defect G MD Me).rank) ℂ,
      (((3 * G ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (MD * MDᴴ + (2 : ℂ) • (Me * Meᴴ)) + B * Bᴴ = 1 := by
  obtain ⟨B, hB⟩ := exists_factor hZ rfl
  refine ⟨B, ?_⟩
  rw [← hB, defect]
  abel

/-- With no extra columns the complement relation holds exactly. -/
theorem complement_eq (G : ℝ) (MD : Matrix (Fin g) κ₁ ℂ) (Me : Matrix (Fin g) κ₂ ℂ)
    (B : Matrix (Fin g) (Fin 0) ℂ)
    (h : (((3 * G ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (MD * MDᴴ + (2 : ℂ) • (Me * Meᴴ)) + B * Bᴴ = 1) :
    (((3 * G ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (MD * MDᴴ + (2 : ℂ) • (Me * Meᴴ)) = 1 := by
  have hB : B * Bᴴ = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  rwa [hB, add_zero] at h

end Defect

end GHUX.Defect
