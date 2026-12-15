/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.GroupTheory.Index

/-!
# Ducci III: cokernel cardinality and the local index factor

For a finite abelian group `C` and an endomorphism `f`, the cokernel of `f` and the kernel of `f`
have the same cardinality. For subgroups `A, B` of an abelian group,
`B.index = (A ⊔ B).index * B.relIndex A`. For a subgroup `L` of finite index in `R` and an
endomorphism `B` of `R` mapping `L` into `L`, the index of `L ⊔ B.range` is the cardinality of the
kernel of the induced map on `R / L`. This is the finite core of the local factor in the odd defect
theorem.

## Main results

* `V451.ducci3_coker_card`: the cokernel and the kernel of an endomorphism of a finite abelian group have the same cardinality
* `V451.ducci3_index_sup`: `B.index = (A ⊔ B).index * B.relIndex A`
* `V451.ducci3_local_factor`: `(L ⊔ B.range).index` is the cardinality of the kernel of the induced map on `R ⧸ L`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; `thm:odd-defect`.
-/

@[expose] public section

open scoped Classical

noncomputable section
namespace V451

theorem ducci3_coker_card {C : Type*} [AddCommGroup C] [Finite C] (f : C →+ C) :
    Nat.card (C ⧸ f.range) = Nat.card f.ker := by
  change f.range.index = Nat.card f.ker
  apply mul_right_cancel₀ (show Nat.card f.range ≠ 0 from Nat.card_pos.ne')
  exact f.range.index_mul_card.trans
    (AddSubgroup.card_ker_mul_card_range f).symm

theorem ducci3_index_sup {R : Type*} [AddCommGroup R] (A B : AddSubgroup R) :
    B.index = (A ⊔ B).index * B.relIndex A := by
  simpa only [AddSubgroup.relIndex_sup_right, Nat.mul_comm] using
    (AddSubgroup.relIndex_mul_index (show B ≤ A ⊔ B from le_sup_right)).symm

theorem ducci3_local_factor {R : Type*} [AddCommGroup R] (L : AddSubgroup R)
    [Finite (R ⧸ L)] (B : R →+ R) (hB : L ≤ L.comap B) :
    (L ⊔ B.range).index = Nat.card (QuotientAddGroup.map L L B hB).ker := by
  let π : R →+ R ⧸ L := QuotientAddGroup.mk' L
  let f : R ⧸ L →+ R ⧸ L := QuotientAddGroup.map L L B hB
  have hrange : f.range = B.range.map π := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective L y
      exact ⟨B a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨b, rfl⟩, rfl⟩
      exact ⟨π b, rfl⟩
  calc
    (L ⊔ B.range).index = (f.range.comap π).index := by
      rw [hrange]
      exact congrArg AddSubgroup.index
        (QuotientAddGroup.comap_map_mk' L B.range).symm
    _ = f.range.index :=
      AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective L)
    _ = Nat.card f.ker := ducci3_coker_card f

end V451
