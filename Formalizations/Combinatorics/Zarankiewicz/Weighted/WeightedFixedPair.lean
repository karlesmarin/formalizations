/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The fixed-pair lemma

The linear algebra of the fixed-pair lemma. If a real PSD matrix `G` has `G u u = c`, `G v v = c l²`
and `G u v = c l`, then `w = l e_u - e_v` satisfies `wᵀ G w = 0`, so `G w = 0` and column `v` is `l`
times column `u`. Conversely, for a symmetric matrix with this proportionality, `G = Pᵀ G' P` where
`G'` is `G` without the row and column of `v` and `P` copies coordinate `u` scaled by `l`; so `G` is
PSD iff `G'` is, and both have the same rank. The deletion is stated both on `Option ι` (deleted
cell `none`) and on an arbitrary index type (deleted cell `v`, kept cells `{i // i ≠ v}`).

## Main results

* `WeightedFixedPair.proportional_columns`: fixed entries `c`, `c l²`, `c l` in a PSD matrix force column `v` = `l` · column `u`
* `WeightedFixedPair.deletion_preserves`: with proportional columns, `G` is PSD iff `G` without `v` is, with the same rank
* `WeightedFixedPair.fixed_pair_certificate`: both parts together on `Option ι`
* `WeightedFixedPair.fixed_pair_arbitrary`: both parts together on an arbitrary index type, deleting `v`

## References

* C. Marín, *Weighted displays in the 5×4 second-order Zarankiewicz problem*, Zenodo (2026), doi:10.5281/zenodo.24889243.
-/

@[expose] public section

noncomputable section
namespace WeightedFixedPair
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed pair: if a PSD matrix has `G u u = c`, `G v v = c l²` and `G u v = c l`, then column `v`
is `l` times column `u`. -/
theorem proportional_columns (G : Matrix ι ι ℝ) (hG : G.PosSemidef)
    (u v : ι) (c l : ℝ) (hu : G u u = c) (hv : G v v = c*l^2)
    (huv : G u v = c*l) : ∀ j, G j v = l * G j u := by
  let w : ι → ℝ := l • Pi.single u 1 - Pi.single v 1
  have hsym : G v u = G u v := by simpa using hG.isHermitian.apply u v
  have hquad : star w ⬝ᵥ (G *ᵥ w) = 0 := by
    simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      single_dotProduct, Matrix.col, hu, hv, huv, hsym, smul_eq_mul]
    ring
  have hker := hG.dotProduct_mulVec_zero_iff.mp hquad
  intro j
  have hj := congrFun hker j
  simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.col, smul_eq_mul] at hj
  linarith

/-- Linear duplication: the extra coordinate is a multiple of the retained one. -/
def duplicate (u : ι) (l : ℝ) : Matrix ι (Option ι) ℝ := fun i j =>
  match j with
  | none => if i = u then l else 0
  | some k => if i = k then 1 else 0

theorem duplicate_factor (G : Matrix (Option ι) (Option ι) ℝ)
    (hG : G.IsHermitian) (u : ι) (l : ℝ)
    (hc : ∀ j, G j none = l * G j (some u)) :
    G = (duplicate u l)ᵀ * (G.submatrix some some) * duplicate u l := by
  have hs (i j) : G i j = G j i := by simpa using hG.apply j i
  ext i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp [duplicate, Matrix.mul_apply, hc, hs none (some u)]
      ring
    | some j =>
      simp [duplicate, Matrix.mul_apply, hs none (some j), hc]
      exact Or.inl (hs (some j) (some u))
  | some i =>
    cases j with
    | none =>
      simp [duplicate, Matrix.mul_apply, hc]
      ring
    | some j => simp [duplicate, Matrix.mul_apply]

/-- Fixed pair, deletion: if column `none` is `l` times column `some u`, then `G` is PSD iff the
matrix without `none` is, and both have the same rank. -/
theorem deletion_preserves (G : Matrix (Option ι) (Option ι) ℝ)
    (hG : G.IsHermitian) (u : ι) (l : ℝ)
    (hc : ∀ j, G j none = l * G j (some u)) :
    (G.PosSemidef ↔ (G.submatrix some some).PosSemidef) ∧
      G.rank = (G.submatrix some some).rank := by
  have hf := duplicate_factor G hG u l hc
  constructor
  · constructor
    · exact fun h => h.submatrix some
    · intro h
      rw [hf]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        h.conjTranspose_mul_mul_same (duplicate u l)
  · apply Nat.le_antisymm
    · conv_lhs => rw [hf]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · exact Matrix.rank_submatrix_le G some some

theorem fixed_pair_certificate (G : Matrix (Option ι) (Option ι) ℝ)
    (hG : G.PosSemidef) (u : ι) (c l : ℝ)
    (hu : G (some u) (some u) = c) (hv : G none none = c*l^2)
    (huv : G (some u) none = c*l) :
    (∀ j, G j none = l * G j (some u)) ∧
      (G.submatrix some some).PosSemidef ∧ G.rank = (G.submatrix some some).rank := by
  have hc := proportional_columns G hG (some u) none c l hu hv huv
  exact ⟨hc, hG.submatrix some, (deletion_preserves G hG.isHermitian u l hc).2⟩

/-- Put the deleted cell at `none`, without changing the retained labels. -/
def deletedEquiv (v : ι) : Option {i : ι // i ≠ v} ≃ ι where
  toFun := fun p => match p with | none => v | some i => i.1
  invFun := fun i => if h : i=v then none else some ⟨i,h⟩
  left_inv := by
    intro p
    cases p with
    | none => simp
    | some i => simp [i.property]
  right_inv := by
    intro i
    by_cases h : i=v <;> simp [h]

theorem deletion_rank_arbitrary (G : Matrix ι ι ℝ) (hG : G.PosSemidef)
    (u v : ι) (huv : u ≠ v) (l : ℝ) (hc : ∀ j, G j v = l * G j u) :
    G.rank = (G.submatrix (Subtype.val : {i : ι // i ≠ v} → ι)
      (Subtype.val : {i : ι // i ≠ v} → ι)).rank := by
  let e := deletedEquiv v
  let H := G.submatrix e e
  have hH : H.PosSemidef := hG.submatrix e
  have hh : ∀ j, H j none = l * H j (some ⟨u,huv⟩) := by
    intro j
    exact hc (e j)
  have hr := (deletion_preserves H hH.isHermitian ⟨u,huv⟩ l hh).2
  have hfull : H.rank = G.rank := Matrix.rank_submatrix G e e
  have hpart : H.submatrix some some =
      G.submatrix (Subtype.val : {i : ι // i ≠ v} → ι)
        (Subtype.val : {i : ι // i ≠ v} → ι) := rfl
  rwa [hfull, hpart] at hr

/-- Fixed pair lemma on an arbitrary index type: proportional columns, and deleting `v` keeps the
PSD property and the rank. -/
theorem fixed_pair_arbitrary (G : Matrix ι ι ℝ) (hG : G.PosSemidef)
    (u v : ι) (huv : u ≠ v) (c l : ℝ)
    (hu : G u u = c) (hv : G v v = c*l^2) (hcross : G u v = c*l) :
    (∀ j, G j v = l * G j u) ∧
      (G.submatrix (Subtype.val : {i : ι // i ≠ v} → ι)
        (Subtype.val : {i : ι // i ≠ v} → ι)).PosSemidef ∧
      G.rank = (G.submatrix (Subtype.val : {i : ι // i ≠ v} → ι)
        (Subtype.val : {i : ι // i ≠ v} → ι)).rank := by
  have hc := proportional_columns G hG u v c l hu hv hcross
  exact ⟨hc,hG.submatrix Subtype.val,deletion_rank_arbitrary G hG u v huv l hc⟩

end WeightedFixedPair
