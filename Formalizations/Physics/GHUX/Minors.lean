/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Finset.Sum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring

/-!
# Complementary minors and diagonals with finite support

For an invertible matrix the main Jacobi identity is obtained. Then a determinant with variable
diagonal is expanded by multilinearity. Over any commutative ring, the crossed block contributes
zero if the sizes differ and a signed square if they coincide. The order of the auxiliary indices
disappears on squaring. One works with finite matrices, without analytic hypotheses.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Minors
open Matrix Finset

variable {ι κ R : Type*} [CommRing R]
variable [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

/-- Retain precisely the indicated rows and insert identity rows elsewhere. -/
def retain (A : Matrix ι ι R) (s : Finset ι) : Matrix ι ι R :=
  of (s.piecewise A.row (1 : Matrix ι ι R).row)

omit [Fintype ι] in
private theorem retain_apply (A : Matrix ι ι R) (s : Finset ι) (i j : ι) :
    retain A s i j = if i ∈ s then A i j else (1 : Matrix ι ι R) i j := by
  by_cases hi : i ∈ s <;> simp [retain, Finset.piecewise, hi]

theorem complementary_minor (A : Matrix ι ι R) (h : IsUnit A.det) (s : Finset ι) :
    A.det * (A⁻¹.submatrix (Subtype.val : s → ι) Subtype.val).det =
      (A.submatrix (Subtype.val : ↥sᶜ → ι) Subtype.val).det := by
  have hm : retain A⁻¹ s * A = retain A sᶜ := by
    ext i j
    by_cases hi : i ∈ s
    · simpa only [Matrix.mul_apply, retain_apply, hi, mem_compl, not_true,
        ite_true, ite_false] using congrArg (fun B : Matrix ι ι R => B i j)
          (Matrix.nonsing_inv_mul A h)
    · simpa only [Matrix.mul_apply, retain_apply, hi, mem_compl, not_false_eq_true,
        ite_true, ite_false] using congrArg (fun B : Matrix ι ι R => B i j)
          (Matrix.one_mul A)
  rw [← det_piecewise_one_eq_submatrix_det, ← det_piecewise_one_eq_submatrix_det,
    mul_comm, ← det_mul]
  exact congrArg Matrix.det hm

theorem diagonal_expansion (A : Matrix ι ι R) (v : ι → R) :
    (diagonal v + A).det = ∑ s : Finset ι, (∏ i ∈ s, v i) * (retain A sᶜ).det := by
  let D := (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
  change D ((diagonal v).row + A.row) = _
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : s.piecewise (diagonal v).row A.row =
      fun i => (if i ∈ s then v i else 1) • (retain A sᶜ).row i := by
    funext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, Matrix.row, retain_apply]
    · by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, Matrix.row, retain_apply, hij]
  rw [he, D.map_smul_univ, Finset.prod_ite_mem, Finset.univ_inter, smul_eq_mul]
  rfl

theorem det_swap (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] :
    (fromBlocks (0 : Matrix ι ι R) 1 1 (0 : Matrix ι ι R)).det =
      (-1) ^ Fintype.card ι := by
  let U := (1 : Matrix ι ι R)
  have he : (fromBlocks U U 0 U) * (fromBlocks 0 U U 0) = fromBlocks U U U 0 := by
    simp [U, fromBlocks_multiply]
  have hd := congrArg Matrix.det he
  simpa only [U, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_one₁₁,
    Matrix.one_mul, zero_sub, det_neg, mul_one] using hd

private theorem square_det (B : Matrix ι ι R) :
    (fromBlocks 0 B Bᵀ 0).det = (-1) ^ Fintype.card ι * B.det ^ 2 := by
  have he : fromBlocks B 0 0 Bᵀ * fromBlocks 0 1 1 0 = fromBlocks 0 B Bᵀ 0 := by
    simp [fromBlocks_multiply]
  rw [← he, det_mul, det_fromBlocks_zero₂₁, det_transpose, det_swap, mul_comm, sq]

theorem equal_sides (B : Matrix ι κ R) (e : ι ≃ κ) :
    (fromBlocks 0 B Bᵀ 0).det =
      (-1) ^ Fintype.card κ * (B.submatrix id e).det ^ 2 := by
  let p := Equiv.sumCongr (Equiv.refl ι) e
  have he : (fromBlocks 0 B Bᵀ 0).submatrix p p =
      fromBlocks 0 (B.submatrix id e) (B.submatrix id e)ᵀ 0 := by
    ext (i | i) (j | j) <;> rfl
  rw [← det_submatrix_equiv_self p, he, square_det, Fintype.card_congr e]

theorem unequal_sides (B : Matrix ι κ R) (h : Fintype.card ι ≠ Fintype.card κ) :
    (fromBlocks 0 B Bᵀ 0).det = 0 := by
  let M := fromBlocks 0 B Bᵀ 0
  rw [det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  suffices hh : (∏ i, M (σ i) i) = 0 by rw [hh, smul_zero]
  by_contra hp
  have nz : ∀ i, M (σ i) i ≠ 0 :=
    fun i hi => hp (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hl (i : ι) : ∃ j : κ, σ (.inl i) = .inr j := by
    cases he : σ (.inl i) with
    | inl a => exact (nz (.inl i) (by rw [he]; rfl)).elim
    | inr b => exact ⟨b, rfl⟩
  have hr (j : κ) : ∃ i : ι, σ (.inr j) = .inl i := by
    cases he : σ (.inr j) with
    | inr b => exact (nz (.inr j) (by rw [he]; rfl)).elim
    | inl a => exact ⟨a, rfl⟩
  choose f hf using hl
  choose g hg using hr
  apply h
  apply Nat.le_antisymm
  · exact Fintype.card_le_of_injective f fun i j he =>
      Sum.inl.inj (σ.injective (by rw [hf, hf, he]))
  · exact Fintype.card_le_of_injective g fun i j he =>
      Sum.inr.inj (σ.injective (by rw [hg, hg, he]))

def restrictEquiv (s t : Finset ι) :
    (↥sᶜ ⊕ ↥tᶜ) ≃ ↥(s.disjSum t)ᶜ where
  toFun := fun
    | .inl i => ⟨.inl i.val, by simpa only [mem_compl, inl_mem_disjSum] using i.property⟩
    | .inr j => ⟨.inr j.val, by simpa only [mem_compl, inr_mem_disjSum] using j.property⟩
  invFun := fun
    | ⟨.inl i, h⟩ => .inl ⟨i, by simpa using h⟩
    | ⟨.inr j, h⟩ => .inr ⟨j, by simpa using h⟩
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro ⟨i | j, h⟩ <;> rfl

/-- Delete the rows in s and columns in t. A nonsquare minor is assigned zero.
Only the square of this quantity will be used, so an arbitrary matching suffices. -/
def minor (B : Matrix ι ι R) (s t : Finset ι) : R :=
  if h : Fintype.card ↥sᶜ = Fintype.card ↥tᶜ then
    ((B.submatrix (Subtype.val : ↥sᶜ → ι) (Subtype.val : ↥tᶜ → ι)).submatrix
      id (Fintype.equivOfCardEq h)).det
  else 0

theorem cross_minor (B : Matrix ι ι R) (s t : Finset ι) :
    (retain (fromBlocks 0 B Bᵀ 0) (s.disjSum t)ᶜ).det =
      (-1) ^ (Fintype.card ι - t.card) * minor B s t ^ 2 := by
  let p := restrictEquiv s t
  let M := fromBlocks 0 B Bᵀ 0
  let Q := B.submatrix (Subtype.val : ↥sᶜ → ι) (Subtype.val : ↥tᶜ → ι)
  have he : (M.submatrix (Subtype.val : ↥(s.disjSum t)ᶜ → ι ⊕ ι) Subtype.val).submatrix p p =
      fromBlocks 0 Q Qᵀ 0 := by
    ext (i | i) (j | j) <;> rfl
  unfold retain
  rw [det_piecewise_one_eq_submatrix_det, ← det_submatrix_equiv_self p, he]
  unfold minor
  split_ifs with h
  · rw [equal_sides Q (Fintype.equivOfCardEq h), Fintype.card_coe, card_compl]
  · rw [unequal_sides Q h, sq, zero_mul, mul_zero]

/-- Joint deletion of active indices and selected diagonals acts by union. -/
private theorem retain_merge (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (E I J : Finset ι) :
    retain (retain A (E.disjSum ∅)ᶜ) (I.disjSum J)ᶜ =
      retain A ((E ∪ I).disjSum J)ᶜ := by
  ext (i | i) j
  · by_cases hi : i ∈ E <;> by_cases hj : i ∈ I <;> simp [retain_apply, hi, hj]
  · simp [retain_apply]

/-- An arbitrary crossed coupling with diagonal perturbations on both copies. -/
def doubled (B : Matrix ι ι R) (v w : ι → R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks (diagonal v) B Bᵀ (diagonal w)

private theorem before_expansion (B : Matrix ι ι R) (v w : ι → R) (E : Finset ι)
    (hv : ∀ i ∈ E, v i = 0) :
    retain (doubled B v w) (E.disjSum ∅)ᶜ =
      diagonal (Sum.elim v w) + retain (fromBlocks 0 B Bᵀ 0) (E.disjSum ∅)ᶜ := by
  ext (i | i) (j | j) <;> by_cases hi : i ∈ E <;>
    simp [retain_apply, doubled, hi, diagonal_apply, Sum.elim, hv, Matrix.one_apply]

private theorem raw_minor_sum (B : Matrix ι ι R) (v w : ι → R) (E : Finset ι)
    (hv : ∀ i ∈ E, v i = 0) :
    (retain (doubled B v w) (E.disjSum ∅)ᶜ).det =
      ∑ I : Finset ι, ∑ J : Finset ι, ((∏ i ∈ I, v i) * (∏ j ∈ J, w j)) *
        ((-1) ^ (Fintype.card ι - J.card) * minor B (E ∪ I) J ^ 2) := by
  rw [before_expansion B v w E hv, diagonal_expansion,
    ← Equiv.sum_comp Finset.sumEquiv.symm.toEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  change (∏ i ∈ I.disjSum J, Sum.elim v w i) * (retain _ (I.disjSum J)ᶜ).det = _
  rw [prod_disjSum, retain_merge, cross_minor]
  rfl

/-- Minor at the first copy of the active sites. -/
def port (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (E : Finset ι) : Matrix E E R :=
  M.submatrix (fun i : E => Sum.inl i.val) (fun i : E => Sum.inl i.val)

/-- Include active sites in the first summand without changing their order. -/
def firstCopy (E : Finset ι) (κ : Type*) : ↥E ≃ ↥(E.disjSum (∅ : Finset κ)) := {
    toFun := fun i => ⟨.inl i.val, inl_mem_disjSum.mpr i.property⟩
    invFun := fun
      | ⟨.inl i, hi⟩ => ⟨i, inl_mem_disjSum.mp hi⟩
      | ⟨.inr j, hj⟩ => (notMem_empty j (inr_mem_disjSum.mp hj)).elim
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨i | j, hj⟩
      · rfl
      · exact (notMem_empty j (inr_mem_disjSum.mp hj)).elim }

theorem port_det (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (E : Finset ι) (h : IsUnit M.det) :
    M.det * (port M⁻¹ E).det = (retain M (E.disjSum ∅)ᶜ).det := by
  let e := firstCopy E ι
  unfold retain
  rw [det_piecewise_one_eq_submatrix_det, ← complementary_minor M h,
    ← det_submatrix_equiv_self e]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_outside {S I : Finset ι} {v : ι → R}
    (h : ∀ i ∉ S, v i = 0) (hI : I ∉ S.powerset) : ∏ i ∈ I, v i = 0 := by
  obtain ⟨i, hi, ho⟩ := Finset.not_subset.mp (mt mem_powerset.mpr hI)
  exact Finset.prod_eq_zero hi (h i ho)

/-- Terms with balanced complements, for arbitrary diagonal weights v and w. -/
def expansion (B : Matrix ι ι R) (v w : ι → R) (E S : Finset ι) : R :=
  ∑ I ∈ S.powerset, ∑ J ∈ S.powerset, if J.card = E.card + I.card then
    ((∏ i ∈ I, v i) * (∏ j ∈ J, w j)) *
      ((-1) ^ (Fintype.card ι - J.card) * minor B (E ∪ I) J ^ 2)
  else 0

theorem signed_minors (B : Matrix ι ι R) (v w : ι → R) (E S : Finset ι)
    (hES : Disjoint E S) (hv : ∀ i ∉ S, v i = 0) (hw : ∀ i ∉ S, w i = 0)
    (h : IsUnit (doubled B v w).det) :
    (doubled B v w).det * (port (doubled B v w)⁻¹ E).det = expansion B v w E S := by
  rw [port_det _ _ h, raw_minor_sum B v w E
    (fun i hi => hv i (Finset.disjoint_left.mp hES hi))]
  unfold expansion
  rw [← Finset.sum_subset (Finset.subset_univ S.powerset) (f := fun I =>
    ∑ J : Finset ι, ((∏ i ∈ I, v i) * (∏ j ∈ J, w j)) *
      ((-1) ^ (Fintype.card ι - J.card) * minor B (E ∪ I) J ^ 2))
    (fun I _ hI => by simp [prod_outside hv hI])]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← Finset.sum_subset (Finset.subset_univ S.powerset) (f := fun J =>
    ((∏ i ∈ I, v i) * (∏ j ∈ J, w j)) *
      ((-1) ^ (Fintype.card ι - J.card) * minor B (E ∪ I) J ^ 2))
    (fun J _ hJ => by simp [prod_outside hw hJ])]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs with hc
  · rfl
  · have hn : Fintype.card ↥(E ∪ I)ᶜ ≠ Fintype.card ↥Jᶜ := by
      have ha := card_le_univ (E ∪ I)
      have hb := card_le_univ J
      have he := card_union_of_disjoint (hES.mono_right (mem_powerset.mp hI))
      rw [Fintype.card_coe, Fintype.card_coe, card_compl, card_compl]
      omega
    rw [minor, dite_eq_right hn, sq, zero_mul, mul_zero, mul_zero]

theorem too_many_ports (B : Matrix ι ι R) (v w : ι → R) (E S : Finset ι)
    (hES : Disjoint E S) (hv : ∀ i ∉ S, v i = 0) (hw : ∀ i ∉ S, w i = 0)
    (h : IsUnit (doubled B v w).det) (hgt : S.card < E.card) :
    (port (doubled B v w)⁻¹ E).det = 0 := by
  apply h.mul_left_cancel
  rw [signed_minors B v w E S hES hv hw h, mul_zero]
  unfold expansion
  refine sum_eq_zero fun I _ => sum_eq_zero fun J hJ => ?_
  have hle := card_le_card (mem_powerset.mp hJ)
  rw [ite_eq_right (show J.card ≠ E.card + I.card by omega)]

theorem saturated (B : Matrix ι ι R) (v w : ι → R) (E S : Finset ι)
    (hES : Disjoint E S) (hv : ∀ i ∉ S, v i = 0) (hw : ∀ i ∉ S, w i = 0)
    (h : IsUnit (doubled B v w).det) (heq : E.card = S.card) :
    (doubled B v w).det * (port (doubled B v w)⁻¹ E).det =
      ((-1) ^ (Fintype.card ι - S.card) * (∏ j ∈ S, w j)) * minor B E S ^ 2 := by
  rw [signed_minors B v w E S hES hv hw h]
  unfold expansion
  rw [sum_eq_single_of_mem ∅ (by simp)]
  · rw [sum_eq_single_of_mem S (by simp)]
    · simp [heq]
      ring
    · intro J hJ hn
      have hlt : J.card < S.card := card_lt_card
        ⟨mem_powerset.mp hJ, fun he => hn (Subset.antisymm (mem_powerset.mp hJ) he)⟩
      rw [ite_eq_right (show J.card ≠ E.card + (∅ : Finset ι).card by omega)]
  · intro I _ hI
    refine sum_eq_zero fun J hJ => ?_
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hI)
    have hle := card_le_card (mem_powerset.mp hJ)
    rw [ite_eq_right (show J.card ≠ E.card + I.card by omega)]

end GHUX.Minors
