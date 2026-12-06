/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Formalizations.Combinatorics.Zarankiewicz.Weighted.WeightedGramEntries
public import Formalizations.Combinatorics.Zarankiewicz.Weighted.WeightedFixedPair

/-!
# The fixed-pair lemma from a displayed form

The fixed-pair lemma stated on the form itself. A displayed form is
`c (x_i y_j + l x_k y_s)² + Σ_a (bilinear form a)²` with `c > 0`, where the two cells `u = (i,j)`
and `v = (k,s)` are distinct and occur in no other form, and `u, v` share a row or a column, or one
of the two other corners of their rectangle is unoccupied. Then every PSD Gram matrix `G` of the
form (not only the displayed one) has `G u u = c`, `G v v = c l²` and `G u v = c l`, so column `v`
is `l` times column `u`, and deleting `v` keeps `G` PSD with the same rank. The other forms are
arbitrary real bilinear forms; positive weights are absorbed in them.

## Main results

* `WeightedIsolatedPair.displayedGram_represents`: the displayed Gram matrix represents the displayed form
* `WeightedIsolatedPair.displayed_entries`: the displayed Gram matrix has entries `c`, `c l²`, `c l` on the pair
* `WeightedIsolatedPair.isolated_pair`: every PSD Gram matrix has column `v` = `l` · column `u`, and deleting `v` keeps PSD and rank

## References

* C. Marín, *Weighted displays in the 5×4 second-order Zarankiewicz problem*, Zenodo (2026), doi:10.5281/zenodo.24889243.
-/

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedIsolatedPair
open Matrix Finset WeightedGramSOS WeightedGramEntries WeightedFixedPair
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
  [DecidableEq ι] [DecidableEq κ]

def pairVector (u v : ι×κ) (l : ℝ) : ι×κ → ℝ := Pi.single u 1 + l • Pi.single v 1

def displayedGram (u v : ι×κ) (c l : ℝ) (rest : Matrix α (ι×κ) ℝ) :
    Matrix (ι×κ) (ι×κ) ℝ :=
  c • vecMulVec (pairVector u v l) (pairVector u v l) + restᵀ * rest

def displayedPolynomial (u v : ι×κ) (c l : ℝ) (rest : Matrix α (ι×κ) ℝ)
    (x : ι→ℝ) (y : κ→ℝ) : ℝ :=
  c*(bilinear (pairVector u v l) x y)^2 + ∑ a, (bilinear (rest a) x y)^2

def occupied (u v : ι×κ) (l : ℝ) (rest : Matrix α (ι×κ) ℝ) : Set (ι×κ) :=
  {p | pairVector u v l p ≠ 0 ∨ ∃ a, rest a p ≠ 0}

def noOccupiedRectangle (u v : ι×κ) (l : ℝ) (rest : Matrix α (ι×κ) ℝ) : Prop :=
  u.1 = v.1 ∨ u.2 = v.2 ∨ (u.1,v.2) ∉ occupied u v l rest ∨
    (v.1,u.2) ∉ occupied u v l rest

theorem pair_bilinear (u v : ι×κ) (l : ℝ) (x : ι→ℝ) (y : κ→ℝ) :
    bilinear (pairVector u v l) x y = x u.1*y u.2 + l*(x v.1*y v.2) := by
  simp [bilinear,pairVector,add_dotProduct,smul_dotProduct,single_dotProduct,cells,smul_eq_mul]

theorem displayedGram_psd (u v : ι×κ) (c l : ℝ) (rest : Matrix α (ι×κ) ℝ)
    (hc : 0 ≤ c) : (displayedGram u v c l rest).PosSemidef := by
  have hp : (vecMulVec (pairVector u v l) (pairVector u v l)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (pairVector u v l)
  have hr : (restᵀ * rest).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self rest
  exact (hp.smul hc).add hr

theorem displayedGram_represents (u v : ι×κ) (c l : ℝ) (rest : Matrix α (ι×κ) ℝ) :
    Represents (displayedPolynomial u v c l rest) (displayedGram u v c l rest) := by
  intro x y
  unfold displayedGram
  rw [Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,
    Matrix.vecMulVec_mulVec,dotProduct_smul,← Matrix.mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]
  simp [displayedPolynomial,bilinear,dotProduct,Matrix.mulVec,sq,mul_comm]

theorem displayed_entries (u v : ι×κ) (huv : u ≠ v) (c l : ℝ)
    (rest : Matrix α (ι×κ) ℝ) (hi : ∀ a, rest a u = 0 ∧ rest a v = 0) :
    (displayedGram u v c l rest) u u = c ∧
    (displayedGram u v c l rest) v v = c*l^2 ∧
    (displayedGram u v c l rest) u v = c*l := by
  have hu a := (hi a).1
  have hv a := (hi a).2
  simp [displayedGram,pairVector,Matrix.vecMulVec_apply,Matrix.mul_apply,hu,hv,huv,huv.symm,sq]

theorem missing_diagonal (u v : ι×κ) (c l : ℝ) (rest : Matrix α (ι×κ) ℝ)
    (p : ι×κ) (hp : p ∉ occupied u v l rest) : (displayedGram u v c l rest) p p = 0 := by
  have hp' : pairVector u v l p = 0 ∧ ∀ a, rest a p = 0 := by
    simpa [occupied] using hp
  simp [displayedGram,Matrix.vecMulVec_apply,Matrix.mul_apply,hp'.1,hp'.2]

/-- A two-cell square `c (u + l v)²` whose cells occur in no other square and do not form a
rectangle with occupied corners: every PSD Gram matrix of the displayed form has column `v` equal to
`l` times column `u`, and deleting `v` keeps the PSD property and the rank. -/
theorem isolated_pair (u v : ι×κ) (huv : u ≠ v) (c l : ℝ) (hc : 0 < c)
    (rest : Matrix α (ι×κ) ℝ) (hi : ∀ a, rest a u = 0 ∧ rest a v = 0)
    (hn : noOccupiedRectangle u v l rest)
    (G : Matrix (ι×κ) (ι×κ) ℝ) (hG : G.PosSemidef)
    (hP : Represents (displayedPolynomial u v c l rest) G) :
    (∀ p, G p v = l * G p u) ∧
      (G.submatrix (Subtype.val : {p : ι×κ // p ≠ v} → ι×κ)
        (Subtype.val : {p : ι×κ // p ≠ v} → ι×κ)).PosSemidef ∧
      G.rank = (G.submatrix (Subtype.val : {p : ι×κ // p ≠ v} → ι×κ)
        (Subtype.val : {p : ι×κ // p ≠ v} → ι×κ)).rank := by
  let H := displayedGram u v c l rest
  have hH : H.PosSemidef := displayedGram_psd u v c l rest hc.le
  have hPH : Represents (displayedPolynomial u v c l rest) H := displayedGram_represents u v c l rest
  have hentries := displayed_entries u v huv c l rest hi
  have hcross : G u v = H u v := by
    rcases u with ⟨i,j⟩
    rcases v with ⟨k,s⟩
    rcases hn with hrow | hcol | hmiss | hmiss
    · cases hrow
      exact same_row_entry hG.isHermitian hH.isHermitian hP hPH i j s
    · cases hcol
      exact same_column_entry hG.isHermitian hH.isHermitian hP hPH i k j
    · exact entry_fixed_by_missing_corner hG hH hP hPH i k j s
        (Or.inl (missing_diagonal _ _ c l rest (i,s) hmiss))
    · exact entry_fixed_by_missing_corner hG hH hP hPH i k j s
        (Or.inr (missing_diagonal _ _ c l rest (k,j) hmiss))
  apply fixed_pair_arbitrary G hG u v huv c l
  · exact (same_diagonal hP hPH u).trans hentries.1
  · exact (same_diagonal hP hPH v).trans hentries.2.1
  · exact hcross.trans hentries.2.2

end WeightedIsolatedPair
