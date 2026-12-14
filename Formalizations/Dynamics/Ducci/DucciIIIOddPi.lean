/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ducci III: the augmentation kernel of a quotient of a group algebra

Let `G` be a finite commutative group, `R` a commutative ring and `τ ∈ G`. An element of the group
algebra `R[G]` maps to zero in `R[G/⟨τ⟩]` if and only if it is a multiple of `τ - 1`. This is the
algebraic core of the odd projection lemma. The injectivity of the character map (non-vanishing of
`L(1, χ)`) and the identification of the quotient with the relevant lattice are not formalized here.

## Main results

* `ducci3_odd_pi_kernel`: the kernel of `R[G] → R[G/⟨τ⟩]` is the set of multiples of `τ - 1`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Lemma `lem:odd-pi`.
-/

@[expose] public section

theorem ducci3_aux_pi_kernel {R G : Type*} [CommRing R] [CommGroup G] (τ : G)
    (x : MonoidAlgebra R G) :
    MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' (Subgroup.zpowers τ)) x = 0 ↔
      ∃ y : MonoidAlgebra R G, x = (MonoidAlgebra.of R G τ - 1) * y := by
  classical
  let I : Ideal (MonoidAlgebra R G) :=
    Ideal.span {MonoidAlgebra.of R G τ - 1}
  let Q : MonoidAlgebra R G →+* (MonoidAlgebra R G) ⧸ I := Ideal.Quotient.mk I
  let f : G →* (MonoidAlgebra R G) ⧸ I :=
    Q.toMonoidHom.comp (MonoidAlgebra.of R G)
  have hτ : f τ = 1 := by
    change Ideal.Quotient.mk I (MonoidAlgebra.of R G τ) = 1
    apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2
    exact Ideal.subset_span (by simp)
  have hker : Subgroup.zpowers τ ≤ f.ker :=
    Subgroup.zpowers_le.mpr hτ
  let g : G ⧸ Subgroup.zpowers τ →* (MonoidAlgebra R G) ⧸ I :=
    QuotientGroup.lift (Subgroup.zpowers τ) f hker
  let ψ : MonoidAlgebra R (G ⧸ Subgroup.zpowers τ) →+*
      (MonoidAlgebra R G) ⧸ I :=
    MonoidAlgebra.liftNCRingHom
      (Q.comp MonoidAlgebra.singleOneRingHom) g (fun _ _ => Commute.all _ _)
  let π := MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' (Subgroup.zpowers τ))
  have hcomp : ψ.comp π = Q := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [ψ, π]
    · intro u
      simp [ψ, π, g, f, MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def]
  constructor
  · intro hx
    have hxQ : Q x = 0 := by
      rw [← hcomp]
      change ψ (π x) = 0
      rw [hx, map_zero]
    have hxI : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hxQ
    exact Ideal.mem_span_singleton.mp hxI
  · rintro ⟨y, rfl⟩
    have hπτ : (QuotientGroup.mk' (Subgroup.zpowers τ)) τ = 1 :=
      (QuotientGroup.eq_one_iff τ).mpr (Subgroup.mem_zpowers τ)
    have hπ : π (MonoidAlgebra.of R G τ) = 1 := by
      change MonoidAlgebra.mapDomain (QuotientGroup.mk' (Subgroup.zpowers τ))
        (MonoidAlgebra.single τ (1 : R)) = 1
      rw [MonoidAlgebra.mapDomain_single, hπτ]
      rfl
    change π ((MonoidAlgebra.of R G τ - 1) * y) = 0
    rw [map_mul, map_sub, map_one, hπ, sub_self, zero_mul]

theorem ducci3_odd_pi_kernel {R G : Type*} [CommRing R] [CommGroup G] [Finite G] (τ : G)
    (x : MonoidAlgebra R G) :
    MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' (Subgroup.zpowers τ)) x = 0 ↔
      ∃ y : MonoidAlgebra R G, x = (MonoidAlgebra.of R G τ - 1) * y := by
  exact ducci3_aux_pi_kernel τ x
