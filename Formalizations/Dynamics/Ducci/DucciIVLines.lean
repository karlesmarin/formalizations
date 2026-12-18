/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Set.Card

/-!
# Ducci IV. A linear form avoiding a family of kernels

For a finite family of nonzero vectors over a field with 1 + 1 ≠ 0, if the rank
is at least the number of indices minus one, there is one linear form with
nonzero value at every vector. The ambient vector space need not be finite
dimensional. A maximal independent subfamily misses at most one vector. The
sum of the coordinates in an extended basis works, possibly after adding one
coordinate a second time.

This is the linear algebra step of the proof of the lemma on lines of prime
order in Carles Marín's Paper IV, The shifts that survive. The rank estimate,
the extension to a character on the group and the arithmetic conclusion of the
lemma are separate statements. This file does not establish them.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The result and its scope are stated above.
-/

@[expose] public section

namespace DucciIVLines

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- At least one coordinate of a nonzero vector is nonzero. -/
theorem coord_ne {ι : Type*} (b : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, b.coord i x ≠ 0 := by
  by_contra h
  apply hx
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact not_ne_iff.mp (not_exists.mp h i)

/-- Doubling one of the coefficients does not introduce a zero on the basis. -/
theorem double_ne {ι : Type*} (b : Basis ι K V) (h2 : (1 : K) + 1 ≠ 0) (i j : ι) :
    (b.sumCoords + b.coord i) (b j) ≠ 0 := by
  classical
  rw [LinearMap.add_apply, b.sumCoords_self_apply, b.coord_apply, b.repr_self_apply]
  split
  · exact h2
  · simp

/-- A form nonzero on the whole basis and on one additional nonzero vector. -/
theorem basis_and_one {ι : Type*} (b : Basis ι K V) (h2 : (1 : K) + 1 ≠ 0)
    {x : V} (hx : x ≠ 0) :
    ∃ f : V →ₗ[K] K, (∀ i, f (b i) ≠ 0) ∧ f x ≠ 0 := by
  by_cases h : b.sumCoords x = 0
  · obtain ⟨i, hi⟩ := coord_ne b hx
    refine ⟨b.sumCoords + b.coord i, double_ne b h2 i, ?_⟩
    rw [LinearMap.add_apply, h, zero_add]
    exact hi
  · refine ⟨b.sumCoords, ?_, h⟩
    intro i
    rw [b.sumCoords_self_apply]
    exact one_ne_zero

/-- It suffices that the set outside an independent subfamily has size at most one. -/
theorem outside_one (h2 : (1 : K) + 1 ≠ 0) {s t : Set V} (hs : LinearIndepOn K id s)
    (ht : ∀ x ∈ t, x ≠ (0 : V)) (hone : (t \ s).Subsingleton) :
    ∃ f : V →ₗ[K] K, ∀ x ∈ t, f x ≠ 0 := by
  let b := Basis.extend hs
  have sub : s ⊆ Set.range b := by
    rw [Basis.range_extend]
    exact hs.subset_extend _
  by_cases h : t ⊆ s
  · refine ⟨b.sumCoords, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := sub (h hx)
    rw [b.sumCoords_self_apply]
    exact one_ne_zero
  · obtain ⟨x, hx, hxs⟩ := Set.not_subset.mp h
    obtain ⟨f, hf, fx⟩ := basis_and_one b h2 (ht x hx)
    refine ⟨f, ?_⟩
    intro y hy
    by_cases hys : y ∈ s
    · obtain ⟨i, rfl⟩ := sub hys
      exact hf i
    · rw [hone (show y ∈ t \ s from ⟨hy, hys⟩) ⟨hx, hxs⟩]
      exact fx

/-- Nonvanishing form for a set whose rank is at most one short of its size. -/
theorem exists_form_set (h2 : (1 : K) + 1 ≠ 0) (t : Set V) (ht : t.Finite)
    (hn : ∀ x ∈ t, x ≠ (0 : V)) (hr : t.ncard ≤ finrank K (span K t) + 1) :
    ∃ f : V →ₗ[K] K, ∀ x ∈ t, f x ≠ 0 := by
  obtain ⟨s, hs, hspan, hi⟩ := exists_linearIndependent K t
  have hs' : LinearIndepOn K id s := hi
  rw [← hspan, finrank_span_set_eq_ncard hs'] at hr
  apply outside_one h2 hs' hn
  have he := Set.ncard_sdiff_add_ncard_of_subset hs ht
  have : Finite (t \ s : Set V) := ht.sdiff
  apply Set.ncard_le_one_iff_subsingleton.mp
  omega

/-- Indexed form of the rank criterion. Repetition and an empty index type are allowed. -/
theorem exists_form {ι : Type*} [Fintype ι] (h2 : (1 : K) + 1 ≠ 0)
    (v : ι → V) (hn : ∀ i, v i ≠ 0)
    (hr : Fintype.card ι - 1 ≤ finrank K (span K (Set.range v))) :
    ∃ f : V →ₗ[K] K, ∀ i, f (v i) ≠ 0 := by
  have hc : (Set.range v).ncard ≤ Fintype.card ι := by
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le
  have hn' : ∀ x ∈ Set.range v, x ≠ (0 : V) := by
    rintro _ ⟨i, rfl⟩
    exact hn i
  obtain ⟨f, hf⟩ := exists_form_set h2 _ (Set.finite_range v) hn' (by omega)
  exact ⟨f, fun i => hf _ ⟨i, rfl⟩⟩

end DucciIVLines
