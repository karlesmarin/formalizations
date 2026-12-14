/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Clos
public import Formalizations.Dynamics.Ducci.DucciI.FourEven
public import Formalizations.Dynamics.Ducci.DucciI.FourThm

/-!
# Ducci I: length four, all moduli

For odd `m > 1`, the first return to the shift subgroup is `D^(2E) = H^(E + 2δ)` and closure is
strong, weak only, or neither according to `E + 2δ mod 4`. For `m = 2^k u` with `u > 1` odd, the
same first return and classification hold with `E`, `δ` computed from `u`. For powers of two,
`K = 0`, every relation holds and closure is trivial.

## Main results

* `DucciI.thm_four_two_pow_mul`: first return and closure classification for `m = 2^k u`, from `u`
* `DucciI.thm_four_pow_two`: for `m = 2^k`: `K = 0`, every relation holds, strong and weak closure
* `DucciI.thm_four_full`: the three cases of the length-four theorem together

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), https://doi.org/10.5281/zenodo.25168975; Theorem `thm:four`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

/-- Length four, `m = 2^k u` with `u > 1` odd: the first return and the classification of closure are those of `u`, with `E` and `δ` defined from `u`. For `k = 0` this is `thm_four`. -/
theorem thm_four_two_pow_mul {u : ℕ} (hu : Odd u) (hu1 : 1 < u) (k : ℕ) {E δ : ℕ}
    (hE : IsLeast (pmSet u) E) (hδ : δ = if (2 : ZMod u) ^ E = -1 then 1 else 0) :
    haveI : NeZero u := ⟨by omega⟩
    (∀ v ∈ cycleSubgroup (2 ^ k * u) 4, (map^[2 * E]) v = shiftZPow ((E : ℤ) + 2 * δ) v) ∧
    IsLeast {α : ℕ | 0 < α ∧ ∃ β : ℤ,
      ∀ v ∈ cycleSubgroup (2 ^ k * u) 4, (map^[α]) v = shiftZPow β v} (2 * E) ∧
    (IsHClosed (2 ^ k * u) 4 ↔ (E + 2 * δ) % 4 = 1 ∨ (E + 2 * δ) % 4 = 3) ∧
    (IsWeaklyHClosed (2 ^ k * u) 4 ∧ ¬ IsHClosed (2 ^ k * u) 4 ↔ (E + 2 * δ) % 4 = 2) ∧
    (¬ IsWeaklyHClosed (2 ^ k * u) 4 ↔ (E + 2 * δ) % 4 = 0) := by
  have : NeZero u := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := thm_four hu hu1 hE hδ
  have hrel := thm_four_even hu k
  have hH : IsHClosed (2 ^ k * u) 4 ↔ IsHClosed u 4 := by
    rw [isHClosed_iff_relation, isHClosed_iff_relation]
    refine exists_congr fun α => and_congr_right fun _ => ?_
    simpa only [shiftZPow_one] using hrel α 1
  have hW : IsWeaklyHClosed (2 ^ k * u) 4 ↔ IsWeaklyHClosed u 4 := by
    rw [isWeaklyHClosed_iff_relation, isWeaklyHClosed_iff_relation]
    refine exists_congr fun α => and_congr_right fun _ => exists_congr fun β =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => hrel α β
  have hset : {α : ℕ | 0 < α ∧ ∃ β : ℤ,
      ∀ v ∈ cycleSubgroup (2 ^ k * u) 4, (map^[α]) v = shiftZPow β v} =
      {α : ℕ | 0 < α ∧ ∃ β : ℤ, ∀ v ∈ cycleSubgroup u 4, (map^[α]) v = shiftZPow β v} := by
    ext α
    exact and_congr_right fun _ => exists_congr fun β => hrel α β
  rw [hset, hH, hW]
  exact ⟨(hrel _ _).mpr h1, h2, h3, h4, h5⟩

/-- Powers of two, length four: the cyclic part `K(ℤ_{2^k}^4)` is trivial, every relation `D^α = H^β` holds on it, and `ℤ_{2^k}^4` is strongly (hence weakly) `H`-closed. -/
theorem thm_four_pow_two (k : ℕ) :
    cycleSubgroup (2 ^ k) 4 = ⊥ ∧
    (∀ (α : ℕ) (β : ℤ), ∀ v ∈ cycleSubgroup (2 ^ k) 4, (map^[α]) v = shiftZPow β v) ∧
    IsHClosed (2 ^ k) 4 ∧ IsWeaklyHClosed (2 ^ k) 4 := by
  have hK := cycleSubgroup_pow_two k
  have hrel : ∀ (α : ℕ) (β : ℤ), ∀ v ∈ cycleSubgroup (2 ^ k) 4,
      (map^[α]) v = shiftZPow β v := by
    intro α β v hv
    rw [hK, AddSubgroup.mem_bot] at hv
    subst hv
    rw [map_iterate_zero, shiftZPow_zero_vec]
  refine ⟨hK, hrel, ?_, ?_⟩
  · rw [isHClosed_iff_relation]
    exact ⟨1, one_pos, fun v hv => by rw [← shiftZPow_one]; exact hrel 1 1 v hv⟩
  · rw [isWeaklyHClosed_iff_relation]
    exact ⟨1, one_pos, 1, by norm_num, by norm_num, one_ne_zero, hrel 1 1⟩

/-- Length four for every modulus: odd `m > 1` (`thm_four`), `m = 2^k u` with `u > 1` odd (`thm_four_two_pow_mul`), and powers of two (`thm_four_pow_two`). -/
theorem thm_four_full :
    (∀ (m : ℕ) [NeZero m], Odd m → 1 < m → ∀ {E δ : ℕ}, IsLeast (pmSet m) E →
      δ = (if (2 : ZMod m) ^ E = -1 then 1 else 0) →
      (∀ v ∈ cycleSubgroup m 4, (map^[2 * E]) v = shiftZPow ((E : ℤ) + 2 * δ) v) ∧
      IsLeast {α : ℕ | 0 < α ∧ ∃ β : ℤ,
        ∀ v ∈ cycleSubgroup m 4, (map^[α]) v = shiftZPow β v} (2 * E) ∧
      (IsHClosed m 4 ↔ (E + 2 * δ) % 4 = 1 ∨ (E + 2 * δ) % 4 = 3) ∧
      (IsWeaklyHClosed m 4 ∧ ¬ IsHClosed m 4 ↔ (E + 2 * δ) % 4 = 2) ∧
      (¬ IsWeaklyHClosed m 4 ↔ (E + 2 * δ) % 4 = 0)) ∧
    (∀ (u : ℕ) (hu : Odd u) (hu1 : 1 < u) (k : ℕ) {E δ : ℕ}, IsLeast (pmSet u) E →
      δ = (if (2 : ZMod u) ^ E = -1 then 1 else 0) →
      haveI : NeZero u := ⟨by omega⟩
      (∀ v ∈ cycleSubgroup (2 ^ k * u) 4, (map^[2 * E]) v = shiftZPow ((E : ℤ) + 2 * δ) v) ∧
      IsLeast {α : ℕ | 0 < α ∧ ∃ β : ℤ,
        ∀ v ∈ cycleSubgroup (2 ^ k * u) 4, (map^[α]) v = shiftZPow β v} (2 * E) ∧
      (IsHClosed (2 ^ k * u) 4 ↔ (E + 2 * δ) % 4 = 1 ∨ (E + 2 * δ) % 4 = 3) ∧
      (IsWeaklyHClosed (2 ^ k * u) 4 ∧ ¬ IsHClosed (2 ^ k * u) 4 ↔ (E + 2 * δ) % 4 = 2) ∧
      (¬ IsWeaklyHClosed (2 ^ k * u) 4 ↔ (E + 2 * δ) % 4 = 0)) ∧
    (∀ k : ℕ, cycleSubgroup (2 ^ k) 4 = ⊥ ∧
      (∀ (α : ℕ) (β : ℤ), ∀ v ∈ cycleSubgroup (2 ^ k) 4, (map^[α]) v = shiftZPow β v) ∧
      IsHClosed (2 ^ k) 4 ∧ IsWeaklyHClosed (2 ^ k) 4) :=
  ⟨fun _ _ hm hm1 _ _ hE hδ => thm_four hm hm1 hE hδ,
    fun _ hu hu1 k _ _ hE hδ => thm_four_two_pow_mul hu hu1 k hE hδ, thm_four_pow_two⟩

end DucciI
