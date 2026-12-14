/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciTailCount
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Field

/-!
# Ducci III: the tail estimate for the cut of the l-adic exponents, in proportions

In the group of units modulo `ℓ ^ L` there are at most `2 m` solutions of `u ^ m = 1` (the counting
bound of the Ducci II tail estimate), so their proportion is at most `2 m / φ (ℓ ^ L)`. On a finite
probability space a union of events with these bounds has proportion at most the sum of the bounds.
With `m = φ (n)` this is the error `∑ 2 φ (n) / φ (ℓ ^ L)` of the tail estimate for the cut of the
exponents. The existence of the densities, their identification with the Haar measure through
Chebotarev and the interchange of the limits are not formalized here.

## Main results

* `DucciIIITail.ncard_pow_eq_one_le`: at most `2 m` solutions of `u ^ m = 1` in the units modulo `ℓ ^ L`
* `DucciIIITail.proportion_le`: the proportion of solutions is at most `2 m / φ (ℓ ^ L)`
* `DucciIIITail.union_bound`: a union of events has proportion at most the sum of the bounds
* `DucciIIITail.error_le_sum`: the error is at most `∑ 2 m / φ (ℓ ^ L)` over the primes of the cut

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Proposition `prop:tail`.
-/

@[expose] public section

namespace DucciIIITail

theorem ncard_pow_eq_one_le {ℓ : ℕ} (hℓ : ℓ.Prime) (L : ℕ) {m : ℕ} (hm : 0 < m) :
    {u : (ZMod (ℓ ^ L))ˣ | u ^ m = 1}.ncard ≤ 2 * m := by
  rw [← Nat.card_coe_set_eq]
  exact DucciTailCount.prime_power hℓ hm L

/-- The proportion of units `u` modulo `ℓ ^ L` with `u ^ m = 1` is at most `2 m / φ (ℓ ^ L)`
(for `m = φ n`, the error of one prime in `prop:tail`). -/
theorem proportion_le {ℓ : ℕ} (hℓ : ℓ.Prime) (L : ℕ) {m : ℕ} (hm : 0 < m) :
    ({u : (ZMod (ℓ ^ L))ˣ | u ^ m = 1}.ncard : ℝ) / Nat.card (ZMod (ℓ ^ L))ˣ
      ≤ 2 * m / (ℓ ^ L).totient := by
  have : NeZero (ℓ ^ L) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  gcongr
  exact_mod_cast ncard_pow_eq_one_le hℓ L hm

/-- Union bound: if each event has proportion at most `ε i`, their union has proportion at
most `∑ ε i`. -/
theorem union_bound {α ι : Type*} [Fintype α] [Nonempty α] (S : Finset ι) (E : ι → Set α)
    (ε : ι → ℝ) (h : ∀ i ∈ S, ((E i).ncard : ℝ) / Fintype.card α ≤ ε i) :
    ((⋃ i ∈ S, E i).ncard : ℝ) / Fintype.card α ≤ ∑ i ∈ S, ε i := by
  classical
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hu : (⋃ i ∈ S, E i).ncard ≤ ∑ i ∈ S, (E i).ncard := by
    have := Finset.card_biUnion_le (s := S) (t := fun i => (E i).toFinset)
    have e : (⋃ i ∈ S, E i) = ↑(S.biUnion fun i => (E i).toFinset) := by ext; simp
    rw [e, Set.ncard_coe_finset]
    exact this.trans (Finset.sum_le_sum fun i _ => le_of_eq (Set.ncard_eq_toFinset_card' _).symm)
  calc ((⋃ i ∈ S, E i).ncard : ℝ) / Fintype.card α
      ≤ (∑ i ∈ S, ((E i).ncard : ℝ)) / Fintype.card α := by
        gcongr; exact_mod_cast hu
    _ = ∑ i ∈ S, ((E i).ncard : ℝ) / Fintype.card α := by rw [Finset.sum_div]
    _ ≤ ∑ i ∈ S, ε i := Finset.sum_le_sum h

/-- The error of `prop:tail` for the cut `k_ℓ < L`: on any finite probability space on which the
events `k_ℓ ≥ L` (`ℓ ∈ S`) are each contained in an event of proportion at most `2 m / φ (ℓ ^ L)`,
the union has proportion at most `∑ ℓ ∈ S, 2 m / φ (ℓ ^ L)`. -/
theorem error_le_sum {α : Type*} [Fintype α] [Nonempty α] (S : Finset ℕ) (E : ℕ → Set α) (L m : ℕ)
    (h : ∀ ℓ ∈ S, ((E ℓ).ncard : ℝ) / Fintype.card α ≤ 2 * m / (ℓ ^ L).totient) :
    ((⋃ ℓ ∈ S, E ℓ).ncard : ℝ) / Fintype.card α ≤ ∑ ℓ ∈ S, 2 * (m : ℝ) / (ℓ ^ L).totient :=
  union_bound S E _ h

end DucciIIITail
