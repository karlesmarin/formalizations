/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.Reconstruccion
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The reconstruction criterion through the rank of the incidence matrix

A binary matrix with one row for each plane, with ones exactly at the characters a, b and a+b. The unary
natural rules are in bijection with its kernel, and they are the actions of V if and only if its rank is
N - r, where N = 2^r - 1. Rank and nullity over the field with two elements.

## Main results

* `incidence_apply`: the row of a plane has ones exactly at a, b and c.
* `parity_iff_ker`: the chosen parities form the kernel of the matrix.
* `reconstructs_iff_rank`: reconstruction holds if and only if the rank is N - r.
* `unary`: bijection with the kernel, rank criterion and minimum number of planes.
-/

@[expose] public section

namespace Rango

open Finset Reconstruccion Module

variable {I D : Type}

theorem plane_distinct (p : Plane I) : p.a ≠ p.b ∧ p.a ≠ p.c ∧ p.b ≠ p.c := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, x, y⟩ := p.onto 1 0
    rw [h] at x
    exact one_ne_zero (x.symm.trans y)
  · obtain ⟨v, _, y⟩ := p.onto 0 1
    have t := p.third v
    rw [← h] at t
    exact one_ne_zero (y.symm.trans (left_eq_add.mp t))
  · obtain ⟨v, x, _⟩ := p.onto 1 0
    have t := p.third v
    rw [← h] at t
    exact one_ne_zero (x.symm.trans (right_eq_add.mp t))

variable [DecidableEq I]

/-- Incidence matrix: one row for each plane, one column for each nonzero character. -/
def incidence (P : D → Plane I) : Matrix D (L I) B :=
  Matrix.of fun d x =>
    (if x = (P d).a then 1 else 0) + (if x = (P d).b then 1 else 0) + (if x = (P d).c then 1 else 0)

theorem incidence_apply (P : D → Plane I) (d : D) (x : L I) :
    incidence P d x = if x = (P d).a ∨ x = (P d).b ∨ x = (P d).c then 1 else 0 := by
  obtain ⟨ab, ac, bc⟩ := plane_distinct (P d)
  simp only [incidence, Matrix.of_apply]
  by_cases ha : x = (P d).a
  · subst ha
    simp [ab, ac]
  by_cases hb : x = (P d).b
  · subst hb
    simp [ab.symm, bc]
  simp [ha, hb]

variable [Fintype I]

theorem incidence_mulVec (P : D → Plane I) (t : L I → B) (d : D) :
    (incidence P).mulVec t d = t (P d).a + t (P d).b + t (P d).c := by
  simp only [Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem parity_iff_ker (P : D → Plane I) (t : L I → B) :
    Parity P t ↔ t ∈ LinearMap.ker (incidence P).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine forall_congr' fun d => ?_
  rw [incidence_mulVec, Pi.zero_apply, CharTwo.add_eq_zero]
  exact eq_comm

/-- The unary natural rules are in bijection with the kernel. -/
def naturalKerEquiv (P : D → Plane I) :
    {F : Rule I D // Natural P F} ≃ LinearMap.ker (incidence P).mulVecLin :=
  (naturalEquiv P).trans (Equiv.subtypeEquivRight (parity_iff_ker P))

/-- The table of a vector, as a linear map. -/
def table : V I →ₗ[B] (L I → B) :=
  LinearMap.pi fun a => ∑ i ∈ a.val, LinearMap.proj i

omit [DecidableEq I] [Fintype I] in
@[simp] theorem table_apply (v : V I) (a : L I) : table v a = ev a v := by
  simp [table, ev]

omit [DecidableEq I] [Fintype I] in
theorem table_injective : Function.Injective (table (I := I)) := by
  intro u v h
  funext i
  have := congrFun h (unitLabel i)
  simpa using this

theorem table_le_ker (P : D → Plane I) :
    LinearMap.range (table (I := I)) ≤ LinearMap.ker (incidence P).mulVecLin := by
  rintro _ ⟨v, rfl⟩
  refine (parity_iff_ker P _).mp fun d => ?_
  simp only [table_apply]
  exact (P d).third v

theorem complete_iff_ker (P : D → Plane I) :
    Complete P ↔ LinearMap.ker (incidence P).mulVecLin ≤ LinearMap.range (table (I := I)) := by
  constructor
  · intro h t ht
    obtain ⟨v, hv⟩ := h t ((parity_iff_ker P t).mpr ht)
    exact ⟨v, funext fun a => (table_apply v a).trans (hv a).symm⟩
  · intro h t ht
    obtain ⟨v, hv⟩ := h ((parity_iff_ker P t).mp ht)
    exact ⟨v, fun a => (congrFun hv a).symm.trans (table_apply v a)⟩

/-- The step from `Complete` to the rank, by rank and nullity: M = N - r. -/
theorem complete_iff_rank (P : D → Plane I) :
    Complete P ↔ (incidence P).rank = 2 ^ Fintype.card I - 1 - Fintype.card I := by
  have sum := LinearMap.finrank_range_add_finrank_ker (incidence P).mulVecLin
  have labels : Fintype.card (L I) = 2 ^ Fintype.card I - 1 := by convert labels_card (I := I)
  rw [finrank_fintype_fun_eq_card, labels] at sum
  have dimv : finrank B (LinearMap.range (table (I := I))) = Fintype.card I := by
    rw [LinearMap.finrank_range_of_inj table_injective, finrank_fintype_fun_eq_card]
  have le := Submodule.finrank_mono (table_le_ker P)
  rw [complete_iff_ker]
  unfold Matrix.rank
  constructor
  · intro h
    have e := le_antisymm h (table_le_ker P)
    rw [e, dimv] at sum
    omega
  · intro h
    have e : finrank B (LinearMap.range (table (I := I))) =
        finrank B (LinearMap.ker (incidence P).mulVecLin) := by omega
    exact (Submodule.eq_of_le_of_finrank_eq (table_le_ker P) e).ge

theorem reconstructs_iff_rank (P : D → Plane I) :
    Reconstructs P ↔ (incidence P).rank = 2 ^ Fintype.card I - 1 - Fintype.card I :=
  (criterion P).trans (complete_iff_rank P)

/-- The unary theorem: bijection with the kernel, rank criterion and exact minimum number of planes. -/
theorem unary (P : D → Plane I) :
    Nonempty ({F : Rule I D // Natural P F} ≃ LinearMap.ker (incidence P).mulVecLin) ∧
    (Reconstructs P ↔ (incidence P).rank = 2 ^ Fintype.card I - 1 - Fintype.card I) ∧
    (∀ (E : Type) [Fintype E] (Q : E → Plane I), Reconstructs Q →
      2 ^ Fintype.card I - 1 - Fintype.card I ≤ Fintype.card E) ∧
    (∃ (E : Type) (fe : Fintype E) (Q : E → Plane I),
      Reconstructs Q ∧ @Fintype.card E fe = 2 ^ Fintype.card I - 1 - Fintype.card I) :=
  ⟨⟨naturalKerEquiv P⟩, reconstructs_iff_rank P, minimum.1, minimum.2⟩

end Rango
