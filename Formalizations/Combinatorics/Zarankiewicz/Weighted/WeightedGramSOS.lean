/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Formalizations.LinearAlgebra.Matrix.PosSemidefRankSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Gram–SOS equivalence for biquadratic forms

A biquadratic form in `x : ι → ℝ` and `y : κ → ℝ` is represented by a symmetric matrix `G` on the
cells `ι × κ` when `P x y = uᵀ G u` with `u = (x_i y_j)`. A PSD Gram matrix of rank `r` gives a sum
of `r` squares of bilinear forms (through the decomposition of `PosSemidefRankSquares`), and a sum
of `r` squares gives a PSD Gram matrix of rank at most `r`; hence the length of a form is at most
`r` iff it has a PSD Gram matrix of rank at most `r`. Positive weights can be absorbed in the
coefficients of the bilinear forms.

## Main results

* `WeightedGramSOS.gram_to_sos`: a PSD Gram matrix gives a sum of `rank G` squares of bilinear forms
* `WeightedGramSOS.sos_to_gram`: a sum of `r` squares has a PSD Gram matrix of rank at most `r`
* `WeightedGramSOS.lengthAtMost_iff_gram`: length at most `r` iff some PSD Gram matrix has rank at most `r`
* `WeightedGramSOS.absorb_weight`: a weight `c ≥ 0` is absorbed as `√c` in the coefficients

## References

* C. Marín, *Weighted displays in the 5×4 second-order Zarankiewicz problem*, Zenodo (2026), doi:10.5281/zenodo.24889243.
-/

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace WeightedGramSOS
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def cells (x : ι → ℝ) (y : κ → ℝ) : ι × κ → ℝ := fun p => x p.1 * y p.2

def bilinear (a : ι × κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ := a ⬝ᵥ cells x y

def Represents (P : (ι → ℝ) → (κ → ℝ) → ℝ)
    (G : Matrix (ι × κ) (ι × κ) ℝ) : Prop :=
  ∀ x y, P x y = cells x y ⬝ᵥ (G *ᵥ cells x y)

def HasSOS (P : (ι → ℝ) → (κ → ℝ) → ℝ) (r : ℕ) : Prop :=
  ∃ a : Fin r → (ι × κ → ℝ), ∀ x y, P x y = ∑ i, (bilinear (a i) x y)^2

def LengthAtMost (P : (ι → ℝ) → (κ → ℝ) → ℝ) (r : ℕ) : Prop :=
  ∃ k, k ≤ r ∧ HasSOS P k

/-- A PSD Gram matrix of a biquadratic form gives a sum of `rank G` squares of bilinear forms. -/
theorem gram_to_sos {P : (ι → ℝ) → (κ → ℝ) → ℝ}
    {G : Matrix (ι × κ) (ι × κ) ℝ} (hG : G.PosSemidef) (hP : Represents P G) :
    HasSOS P G.rank := by
  obtain ⟨a, ha⟩ := PosSemidefRankSquares.quadForm_eq_sum_sq hG rfl
  exact ⟨a, fun x y => (hP x y).trans (ha (cells x y))⟩

/-- A sum of `r` squares of bilinear forms has a PSD Gram matrix of rank at most `r`. -/
theorem sos_to_gram {P : (ι → ℝ) → (κ → ℝ) → ℝ} {r : ℕ} (h : HasSOS P r) :
    ∃ G : Matrix (ι × κ) (ι × κ) ℝ,
      G.PosSemidef ∧ G.rank ≤ r ∧ Represents P G := by
  obtain ⟨a, ha⟩ := h
  let B : Matrix (Fin r) (ι × κ) ℝ := a
  refine ⟨Bᵀ * B, ?_, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  · exact (Matrix.rank_mul_le_right _ _).trans (by simpa using Matrix.rank_le_card_height B)
  · intro x y
    rw [ha x y, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, Matrix.mulVec, bilinear, B, sq]

/-- Gram–SOS equivalence: a form has length at most `r` iff it has a PSD Gram matrix of rank at most
`r`. -/
theorem lengthAtMost_iff_gram {P : (ι → ℝ) → (κ → ℝ) → ℝ} {r : ℕ} :
    LengthAtMost P r ↔ ∃ G : Matrix (ι × κ) (ι × κ) ℝ,
      G.PosSemidef ∧ G.rank ≤ r ∧ Represents P G := by
  constructor
  · rintro ⟨k, hk, hs⟩
    obtain ⟨G, hG, hr, hP⟩ := sos_to_gram hs
    exact ⟨G, hG, hr.trans hk, hP⟩
  · rintro ⟨G, hG, hr, hP⟩
    exact ⟨G.rank, hr, gram_to_sos hG hP⟩

theorem bilinear_add_left (a : ι × κ → ℝ) (x x' : ι → ℝ) (y : κ → ℝ) :
    bilinear a (x+x') y = bilinear a x y + bilinear a x' y := by
  simp [bilinear, cells, dotProduct, add_mul, mul_add, Finset.sum_add_distrib]

theorem bilinear_add_right (a : ι × κ → ℝ) (x : ι → ℝ) (y y' : κ → ℝ) :
    bilinear a x (y+y') = bilinear a x y + bilinear a x y' := by
  simp [bilinear, cells, dotProduct, mul_add, Finset.sum_add_distrib]

theorem bilinear_smul_left (a : ι × κ → ℝ) (t : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinear a (t • x) y = t * bilinear a x y := by
  simp [bilinear, cells, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem bilinear_smul_right (a : ι × κ → ℝ) (t : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinear a x (t • y) = t * bilinear a x y := by
  simp [bilinear, cells, dotProduct, Finset.mul_sum, mul_left_comm]

/-- Positive weights can be absorbed in real bilinear coefficients. -/
theorem absorb_weight (a : ι × κ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (x : ι → ℝ) (y : κ → ℝ) :
    (bilinear (Real.sqrt c • a) x y)^2 = c * (bilinear a x y)^2 := by
  simp only [bilinear, smul_dotProduct, smul_eq_mul, mul_pow, Real.sq_sqrt hc]

example : HasSOS (fun (x : Fin 1 → ℝ) (y : Fin 1 → ℝ) => (x 0*y 0)^2) 1 := by
  refine ⟨fun _ _ => 1, ?_⟩
  intro x y
  simp [bilinear, cells, dotProduct, Fintype.sum_prod_type]

example : ¬ HasSOS (fun (x : Fin 1 → ℝ) (y : Fin 1 → ℝ) => (x 0*y 0)^2) 0 := by
  rintro ⟨a, ha⟩
  have h := ha (fun _ => 1) (fun _ => 1)
  norm_num at h

end WeightedGramSOS
