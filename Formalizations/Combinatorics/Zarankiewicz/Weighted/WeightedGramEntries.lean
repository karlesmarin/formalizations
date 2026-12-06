/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Formalizations.Combinatorics.Zarankiewicz.Weighted.WeightedGramSOS
public import Mathlib.Tactic.Linarith

/-!
# Structure of the Gram fibre of a biquadratic form

The Gram matrices of one biquadratic form differ by matrices representing the zero form. A symmetric
matrix represents zero iff every rectangle sum `M (i,j) (k,l) + M (i,l) (k,j)` vanishes (in
particular its diagonal and its entries within a row or a column vanish). Hence two Gram matrices of
the same form share the diagonal, the entries between cells in a common row or column, and the
rectangle sums. A PSD matrix with a zero diagonal entry vanishes on that row and column; so two PSD
Gram matrices agree on the entry between opposite corners of a rectangle whose other corner is
unoccupied.

## Main results

* `WeightedGramEntries.kernel_iff_rectangle`: a symmetric matrix represents zero iff its rectangle sums vanish
* `WeightedGramEntries.same_diagonal`: two Gram matrices of one form have the same diagonal
* `WeightedGramEntries.same_rectangle_sum`: two symmetric Gram matrices of one form have the same rectangle sums
* `WeightedGramEntries.same_row_entry`: entries between cells of a common row are fixed by the form
* `WeightedGramEntries.same_column_entry`: entries between cells of a common column are fixed by the form
* `WeightedGramEntries.row_zero`: a PSD matrix with zero diagonal entry vanishes on that row
* `WeightedGramEntries.entry_fixed_by_missing_corner`: two PSD Gram matrices agree on a rectangle entry when one other corner is unoccupied

## References

* C. Marín, *Weighted displays in the 5×4 second-order Zarankiewicz problem*, Zenodo (2026), doi:10.5281/zenodo.24889243.
-/

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedGramEntries
open Matrix Finset WeightedGramSOS
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem cells_single (i : ι) (j : κ) :
    cells (Pi.single i (1:ℝ)) (Pi.single j (1:ℝ)) = Pi.single (i,j) 1 := by
  ext ⟨a,b⟩
  by_cases ha : i=a <;> by_cases hb : j=b <;>
    simp [cells, ha, hb]

theorem cells_add_left (x x' : ι → ℝ) (y : κ → ℝ) :
    cells (x+x') y = cells x y + cells x' y := by
  ext p
  simp [cells, add_mul]

theorem cells_add_right (x : ι → ℝ) (y y' : κ → ℝ) :
    cells x (y+y') = cells x y + cells x y' := by
  ext p
  simp [cells, mul_add]

def Kernel (M : Matrix (ι×κ) (ι×κ) ℝ) : Prop :=
  ∀ x y, cells x y ⬝ᵥ (M *ᵥ cells x y) = 0

theorem kernel_diagonal {M : Matrix (ι×κ) (ι×κ) ℝ} (h : Kernel M) (i : ι) (j : κ) :
    M (i,j) (i,j) = 0 := by
  have hv := h (Pi.single i 1) (Pi.single j 1)
  simpa [cells_single, Matrix.mulVec_single_one, single_dotProduct, Matrix.col] using hv

theorem kernel_same_row {M : Matrix (ι×κ) (ι×κ) ℝ} (hM : M.IsHermitian)
    (h : Kernel M) (i : ι) (j l : κ) : M (i,j) (i,l) = 0 := by
  have hv := h (Pi.single i 1) (Pi.single j 1 + Pi.single l 1)
  rw [cells_add_right, cells_single, cells_single] at hv
  simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    single_dotProduct, Matrix.col, kernel_diagonal h] at hv
  have hs := hM.apply (i,j) (i,l)
  simp only [star_trivial] at hs
  linarith

theorem kernel_same_column {M : Matrix (ι×κ) (ι×κ) ℝ} (hM : M.IsHermitian)
    (h : Kernel M) (i k : ι) (j : κ) : M (i,j) (k,j) = 0 := by
  have hv := h (Pi.single i 1 + Pi.single k 1) (Pi.single j 1)
  rw [cells_add_left, cells_single, cells_single] at hv
  simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    single_dotProduct, Matrix.col, kernel_diagonal h] at hv
  have hs := hM.apply (i,j) (k,j)
  simp only [star_trivial] at hs
  linarith

theorem kernel_rectangle {M : Matrix (ι×κ) (ι×κ) ℝ} (hM : M.IsHermitian)
    (h : Kernel M) (i k : ι) (j l : κ) :
    M (i,j) (k,l) + M (i,l) (k,j) = 0 := by
  have hv := h (Pi.single i 1 + Pi.single k 1) (Pi.single j 1 + Pi.single l 1)
  simp only [cells_add_left, cells_add_right, cells_single] at hv
  simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    single_dotProduct, Matrix.col, kernel_same_row hM h, kernel_same_column hM h] at hv
  have hs := hM.apply (i,j) (k,l)
  have hs' := hM.apply (i,l) (k,j)
  simp only [star_trivial] at hs hs'
  linarith

theorem kernel_of_rectangle {M : Matrix (ι×κ) (ι×κ) ℝ}
    (h : ∀ i k j l, M (i,j) (k,l) + M (i,l) (k,j) = 0) : Kernel M := by
  intro x y
  let e : ((ι×κ)×(ι×κ)) ≃ ((ι×κ)×(ι×κ)) :=
    { toFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      invFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let F : ((ι×κ)×(ι×κ)) → ℝ :=
    fun p => M p.1 p.2 * (x p.1.1*y p.1.2) * (x p.2.1*y p.2.2)
  have ha (p : (ι×κ)×(ι×κ)) : F (e p) = -F p := by
    have hh := h p.1.1 p.2.1 p.1.2 p.2.2
    have hm : M (p.1.1,p.2.2) (p.2.1,p.1.2) = -M p.1 p.2 := by
      simpa using (eq_neg_of_add_eq_zero_right hh)
    change M (p.1.1,p.2.2) (p.2.1,p.1.2) * (x p.1.1*y p.2.2) * (x p.2.1*y p.1.2) =
      -(M p.1 p.2 * (x p.1.1*y p.1.2) * (x p.2.1*y p.2.2))
    rw [hm]
    ring
  have hs : (∑ p, F p) = -(∑ p, F p) := by
    calc
      _ = ∑ p, F (e p) := (Equiv.sum_comp e F).symm
      _ = ∑ p, -F p := Finset.sum_congr rfl (fun p _ => ha p)
      _ = _ := Finset.sum_neg_distrib F
  have hz : (∑ p, F p) = 0 := by linarith
  have he : cells x y ⬝ᵥ (M *ᵥ cells x y) = ∑ p, F p := by
    simp [dotProduct, Matrix.mulVec, F, cells, Fintype.sum_prod_type,
      Finset.mul_sum, mul_assoc, mul_left_comm]
  exact he.trans hz

/-- A symmetric matrix represents the zero form iff its rectangle sums vanish. -/
theorem kernel_iff_rectangle {M : Matrix (ι×κ) (ι×κ) ℝ} (hM : M.IsHermitian) :
    Kernel M ↔ ∀ i k j l, M (i,j) (k,l) + M (i,l) (k,j) = 0 :=
  ⟨fun h => kernel_rectangle hM h, kernel_of_rectangle⟩

theorem difference_kernel {P : (ι→ℝ) → (κ→ℝ) → ℝ}
    {G H : Matrix (ι×κ) (ι×κ) ℝ} (hG : Represents P G) (hH : Represents P H) :
    Kernel (G-H) := by
  intro x y
  simp [Matrix.sub_mulVec, dotProduct_sub, ← hG x y, ← hH x y]

/-- Two Gram matrices of the same form have the same diagonal. -/
theorem same_diagonal {P : (ι→ℝ) → (κ→ℝ) → ℝ}
    {G H : Matrix (ι×κ) (ι×κ) ℝ} (hG : Represents P G) (hH : Represents P H) (p : ι×κ) :
    G p p = H p p := by
  have h := kernel_diagonal (difference_kernel hG hH) p.1 p.2
  simpa [sub_eq_zero] using h

theorem same_rectangle_sum {P : (ι→ℝ) → (κ→ℝ) → ℝ}
    {G H : Matrix (ι×κ) (ι×κ) ℝ} (hsG : G.IsHermitian) (hsH : H.IsHermitian)
    (hG : Represents P G) (hH : Represents P H) (i k : ι) (j l : κ) :
    G (i,j) (k,l) + G (i,l) (k,j) = H (i,j) (k,l) + H (i,l) (k,j) := by
  have h := kernel_rectangle (hsG.sub hsH) (difference_kernel hG hH) i k j l
  simp only [Matrix.sub_apply] at h
  linarith

theorem same_row_entry {P : (ι→ℝ) → (κ→ℝ) → ℝ}
    {G H : Matrix (ι×κ) (ι×κ) ℝ} (hsG : G.IsHermitian) (hsH : H.IsHermitian)
    (hG : Represents P G) (hH : Represents P H) (i : ι) (j l : κ) :
    G (i,j) (i,l) = H (i,j) (i,l) := by
  have h := kernel_same_row (hsG.sub hsH) (difference_kernel hG hH) i j l
  simpa [sub_eq_zero] using h

theorem same_column_entry {P : (ι→ℝ) → (κ→ℝ) → ℝ}
    {G H : Matrix (ι×κ) (ι×κ) ℝ} (hsG : G.IsHermitian) (hsH : H.IsHermitian)
    (hG : Represents P G) (hH : Represents P H) (i k : ι) (j : κ) :
    G (i,j) (k,j) = H (i,j) (k,j) := by
  have h := kernel_same_column (hsG.sub hsH) (difference_kernel hG hH) i k j
  simpa [sub_eq_zero] using h

theorem column_zero {G : Matrix (ι×κ) (ι×κ) ℝ} (hG : G.PosSemidef) (p : ι×κ)
    (hp : G p p = 0) : ∀ q, G q p = 0 := by
  have hz : star (Pi.single p (1:ℝ)) ⬝ᵥ (G *ᵥ Pi.single p 1) = 0 := by
    simp [single_dotProduct, Matrix.col, hp]
  have hk := hG.dotProduct_mulVec_zero_iff.mp hz
  intro q
  simpa [Matrix.mulVec_single_one, Matrix.col] using congrFun hk q

theorem row_zero {G : Matrix (ι×κ) (ι×κ) ℝ} (hG : G.PosSemidef) (p : ι×κ)
    (hp : G p p = 0) : ∀ q, G p q = 0 := by
  intro q
  have hs := hG.isHermitian.apply p q
  simpa [column_zero hG p hp q] using hs.symm

/-- Two PSD Gram matrices of the same form agree on a rectangle entry when one of the two other
corners is an unoccupied cell (zero diagonal). -/
theorem entry_fixed_by_missing_corner {P : (ι→ℝ) → (κ→ℝ) → ℝ}
    {G H : Matrix (ι×κ) (ι×κ) ℝ} (hsG : G.PosSemidef) (hsH : H.PosSemidef)
    (hG : Represents P G) (hH : Represents P H) (i k : ι) (j l : κ)
    (hcorner : H (i,l) (i,l) = 0 ∨ H (k,j) (k,j) = 0) :
    G (i,j) (k,l) = H (i,j) (k,l) := by
  have hr := same_rectangle_sum hsG.isHermitian hsH.isHermitian hG hH i k j l
  rcases hcorner with ha | hb
  · have hga : G (i,l) (i,l) = 0 := (same_diagonal hG hH (i,l)).trans ha
    rw [row_zero hsG (i,l) hga (k,j), row_zero hsH (i,l) ha (k,j)] at hr
    simpa using hr
  · have hgb : G (k,j) (k,j) = 0 := (same_diagonal hG hH (k,j)).trans hb
    rw [column_zero hsG (k,j) hgb (i,l), column_zero hsH (k,j) hb (i,l)] at hr
    simpa using hr

end WeightedGramEntries
