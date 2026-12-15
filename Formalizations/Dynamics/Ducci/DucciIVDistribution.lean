/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Ducci IV: the distribution relation of π_b

The relation of distribution of `π_b(s) = 2 - ζ_b^s - ζ_b^{-s} = (1 - ζ_b^s)(1 - ζ_b^{-s})` behind
the presentation of the local quotient: factoring `1 - X^t` over the `t`-th roots of unity,
`∏_{μ^t = 1} (1 - μ y) = 1 - y^t`, so that the product of `π` over the `t` roots of `Y^t = x` is
`π(x)`. Stated in any field with a primitive `t`-th root of unity. The two consequences for the
fibres of `U_{bt} → U_b` (the full fibre when `t ∣ b`, and the quotient by the one non-unit lift
when `t ∤ b`) are not formalized here, and neither is the presentation of the local quotient itself
(its isomorphism with a quotient of `ℤ_ℓ[C]`, freeness and rank).

## Main results

* `DucciIVDistribution.prod_one_sub`: `∏_{μ^t = 1} (1 - μ y) = 1 - y^t`
* `DucciIVDistribution.prod_one_sub_inv`: the same with `μ⁻¹`
* `DucciIVDistribution.prod_pi`: `∏_{μ^t = 1} π(μ y) = π(y^t)` with `π(a) = 2 - a - a⁻¹`

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Section "An integral presentation" (the relation of distribution used in the proof of the proposition on the presentation).
-/

@[expose] public section

namespace DucciIVDistribution

open Polynomial

variable {K : Type*} [Field K]

/-- `π(a) = 2 - a - a⁻¹ = (1 - a)(1 - a⁻¹)`. -/
def pi (a : K) : K := 2 - a - a⁻¹

theorem pi_eq (a : K) (ha : a ≠ 0) : pi a = (1 - a) * (1 - a⁻¹) := by
  unfold pi
  field_simp
  ring

/-- Factorisation of `1 - X^t`: `∏_{μ^t = 1} (1 - μ y) = 1 - y^t`. -/
theorem prod_one_sub {t : ℕ} (ht : 0 < t) {ζ : K} (hζ : IsPrimitiveRoot ζ t) (y : K) :
    ∏ μ ∈ nthRootsFinset t (1 : K), (1 - μ * y) = 1 - y ^ t := by
  have := hζ.pow_sub_pow_eq_prod_sub_mul (1 : K) y ht
  rw [one_pow] at this
  exact this.symm

theorem prod_one_sub_inv {t : ℕ} (ht : 0 < t) {ζ : K} (hζ : IsPrimitiveRoot ζ t) (y : K) :
    ∏ μ ∈ nthRootsFinset t (1 : K), (1 - μ⁻¹ * y) = 1 - y ^ t := by
  rw [← prod_one_sub ht hζ y]
  refine Finset.prod_nbij' (fun μ => μ⁻¹) (fun ν => ν⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    rw [mem_nthRootsFinset ht] at hμ ⊢
    rw [inv_pow, hμ, inv_one]
  · intro ν hν
    rw [mem_nthRootsFinset ht] at hν ⊢
    rw [inv_pow, hν, inv_one]
  · intro μ _; simp
  · intro ν _; simp
  · intro μ _; simp

/-- The distribution relation: `∏_{μ^t = 1} π(μ y) = π(y^t)`. -/
theorem prod_pi {t : ℕ} (ht : 0 < t) {ζ : K} (hζ : IsPrimitiveRoot ζ t) (y : K) (hy : y ≠ 0) :
    ∏ μ ∈ nthRootsFinset t (1 : K), pi (μ * y) = pi (y ^ t) := by
  have hμ : ∀ μ ∈ nthRootsFinset t (1 : K), μ * y ≠ 0 := by
    intro μ hm
    have : μ ≠ 0 := by
      intro h0
      rw [mem_nthRootsFinset ht] at hm
      rw [h0, zero_pow ht.ne'] at hm
      exact zero_ne_one hm
    exact mul_ne_zero this hy
  have hyt : y ^ t ≠ 0 := pow_ne_zero _ hy
  rw [pi_eq _ hyt, ← prod_one_sub ht hζ y]
  have h2 : (1 - (y ^ t)⁻¹) = ∏ μ ∈ nthRootsFinset t (1 : K), (1 - μ⁻¹ * y⁻¹) := by
    rw [prod_one_sub_inv ht hζ y⁻¹, inv_pow]
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ hm => ?_
  rw [pi_eq _ (hμ μ hm), mul_inv]

end DucciIVDistribution
