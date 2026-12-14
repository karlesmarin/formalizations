/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Ducci III: the Minkowski step for number fields unramified at every prime

A number field in which no rational prime ramifies has degree one over the rationals, which is
Minkowski's theorem in the form that every number field other than the rationals is ramified at some
prime. Unramifiedness at a prime also descends from a number field to any of its subfields, because
the discriminant of the subfield divides that of the extension. These are the two steps of the
linear disjointness argument for the independence of the densities. The linear disjointness of the
towers, the densities and the product formula are not formalized here.

## Main results

* `ducci3_unramified_rat`: a number field unramified at every prime has degree one over the rationals
* `ducci3_unramified_descends`: unramifiedness at a prime descends from a number field to a subfield

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Theorem `thm:indep`.
-/

@[expose] public section

theorem ducci3_unramified_rat (K : Type*) [Field K] [NumberField K]
    (h : ∀ p : ℕ, p.Prime →
      Algebra.IsUnramifiedIn (NumberField.RingOfIntegers K) (Ideal.span {(p : ℤ)})) :
    Module.finrank ℚ K = 1 := by
  by_contra hdeg
  obtain ⟨p, hp, hpbad⟩ :=
    NumberField.exists_not_isUnramifiedIn
      (K := K) (𝒪 := NumberField.RingOfIntegers K) hdeg
  exact hpbad (h p hp)

theorem ducci3_unramified_descends (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {p : ℕ} (hp : p.Prime)
    (h : Algebra.IsUnramifiedIn (NumberField.RingOfIntegers E) (Ideal.span {(p : ℤ)})) :
    Algebra.IsUnramifiedIn (NumberField.RingOfIntegers F) (Ideal.span {(p : ℤ)}) := by
  have hpZ : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  apply (NumberField.not_dvd_discr_iff_isUnramifiedIn
    F (NumberField.RingOfIntegers F) hpZ).mp
  intro hpF
  exact ((NumberField.not_dvd_discr_iff_isUnramifiedIn
    E (NumberField.RingOfIntegers E) hpZ).mpr h)
    (dvd_trans hpF (NumberField.discr_dvd_discr F E))
