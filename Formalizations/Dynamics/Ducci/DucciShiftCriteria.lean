/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum

/-!
# Common phases, divisibility in a retract and conditional length-six weights


## Results and constructions

* `DucciShiftCriteria.commonPhase`
* `DucciShiftCriteria.normalizedCommonPhase`
* `DucciShiftCriteria.fixed_nsmul_image`
* `DucciShiftCriteria.lengthSixWeights`
-/

@[expose] public section

namespace DucciShiftCriteria

/-- In the same finite order, membership in the powers of the second
element is equivalent to a coprime phase. -/
theorem commonPhase {G : Type*} [Group G] [Finite G] {x y : G}
    (hxy : orderOf x = orderOf y) :
    x ∈ Submonoid.powers y ↔
      ∃ j : ℕ, Nat.Coprime j (orderOf y) ∧ y ^ j = x := by
  constructor
  · rintro ⟨j, hj⟩
    change y ^ j = x at hj
    refine ⟨j, ?_, hj⟩
    have hp : orderOf (y ^ j) = orderOf y := by rw [hj, hxy]
    rw [orderOf_pow] at hp
    have hd : Nat.gcd (orderOf y) j = 1 := by
      by_contra hn
      have hpos : 0 < Nat.gcd (orderOf y) j :=
        Nat.gcd_pos_of_pos_left j (orderOf_pos y)
      have hgt : 1 < Nat.gcd (orderOf y) j := by omega
      exact (Nat.ne_of_lt (Nat.div_lt_self (orderOf_pos y) hgt)) hp
    simpa [Nat.Coprime, Nat.gcd_comm] using hd
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- The two normalized generators of order d agree up to a coprime
phase exactly when the first is a power of the second. -/
theorem normalizedCommonPhase {G : Type*} [Group G] [Finite G]
    (D H : G) (d : ℕ) (hD : d ∣ orderOf D) (hH : d ∣ orderOf H) :
    D ^ (orderOf D / d) ∈ Submonoid.powers (H ^ (orderOf H / d)) ↔
      ∃ j : ℕ, Nat.Coprime j d ∧ (H ^ (orderOf H / d)) ^ j = D ^ (orderOf D / d) := by
  have hoD := orderOf_pow_orderOf_div (orderOf_pos D).ne' hD
  have hoH := orderOf_pow_orderOf_div (orderOf_pos H).ne' hH
  simpa only [hoH] using (commonPhase (hoD.trans hoH.symm))

/-- A point fixed by a retraction and divisible by p has a p-preimage
in the image of the retraction. -/
theorem fixed_nsmul_image {M : Type*} [AddMonoid M]
    (r : M →+ M) (p : ℕ) {v w : M} (hv : r v = v) (hw : v = p • w) :
    v = p • r w := by
  calc
    v = r v := hv.symm
    _ = r (p • w) := congrArg r hw
    _ = p • r w := map_nsmul r p w

/-- Rational weights conditional on the specified arithmetic probabilities. -/
theorem lengthSixWeights :
    (1 - (9/56 : ℚ)) * (1 - 1/13) / 2 = 141/364 ∧
      (9/56 : ℚ) * (1 - 1/13) / 2 = 27/364 ∧
      (1 - (9/56 : ℚ)) * (1/13) / 2 = 47/1456 ∧
      (1 + (9/56 : ℚ) * (1/13)) / 2 = 737/1456 := by
  norm_num

end DucciShiftCriteria
