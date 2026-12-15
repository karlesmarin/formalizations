/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Ducci III: the rank of the kernel of the projection onto a cyclic quotient

For a finite commutative group `G` and `τ ∈ G`, the kernel of the linear map `k[G] → k[G / ⟨τ⟩]`
induced by the quotient has dimension `|G| - |G| / ord τ` over any field `k`. A helper gives the
dimension of the kernel of the map induced on finitely supported functions by any surjection of
finite sets.

## Main results

* `V451.ducci3_odd_character_rank`: the kernel of `k[G] → k[G / ⟨τ⟩]` has dimension `|G| - |G| / ord τ`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; `prop:odd-character`.
-/

@[expose] public section

open scoped Classical

noncomputable section
namespace V451

theorem ducci3_aux_finrank_ker_lmapDomain {k α β : Type*} [Field k]
    [Fintype α] [Fintype β] (f : α → β) (hf : Function.Surjective f) :
    Module.finrank k (LinearMap.ker (Finsupp.lmapDomain k k f)) =
      Fintype.card α - Fintype.card β := by
  let F : (α →₀ k) →ₗ[k] (β →₀ k) := Finsupp.lmapDomain k k f
  have hsurj : Function.Surjective F := Finsupp.mapDomain_surjective hf
  have hrange : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker F
  rw [hrange] at hdim
  have hcard : Fintype.card β + Module.finrank k F.ker = Fintype.card α := by
    simpa only [finrank_top, Module.finrank_finsupp_self] using hdim
  change Module.finrank k F.ker = _
  omega

theorem ducci3_odd_character_rank {k G : Type*} [Field k] [CommGroup G]
    [Fintype G] (τ : G) :
    Module.finrank k (LinearMap.ker
      (Finsupp.lmapDomain k k (QuotientGroup.mk : G → G ⧸ Subgroup.zpowers τ))) =
      Fintype.card G - Fintype.card G / orderOf τ := by
  let _ : Fintype (G ⧸ Subgroup.zpowers τ) := Fintype.ofFinite _
  have hcard : Fintype.card (G ⧸ Subgroup.zpowers τ) =
      Fintype.card G / orderOf τ := by
    rw [← Nat.card_eq_fintype_card]
    change (Subgroup.zpowers τ).index = _
    simp only [Subgroup.index_eq_card_div, Nat.card_eq_fintype_card,
      Fintype.card_zpowers]
  simpa only [hcard] using
    (ducci3_aux_finrank_ker_lmapDomain (k := k)
      (QuotientGroup.mk : G → G ⧸ Subgroup.zpowers τ)
      QuotientGroup.mk_surjective)

end V451
