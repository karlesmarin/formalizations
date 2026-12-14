/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Three3

/-!
# Ducci I: length three, first return and closure

For `m = 2^a u` with `u` odd and `w = ord_{3u}(4)`: if `m = 2` the first return is `D = H^2`; if
`m > 2` it is `D^(2w) = H^w`, and closure is strong exactly when `3 ∤ w`, which is equivalent to
`3 ∤ u` and `3 ∤ ord_u(2)`; for `u = 1` closure is always strong.

## Main results

* `DucciI.rel_all`: the relations `D^α = H^β` on `K(ℤ_m^3)` for every `m`
* `DucciI.thm_three_gt`: for `m > 2`: first return `D^(2w) = H^w`, closure strong iff `3 ∤ w`
* `DucciI.thm_three_two`: for `m = 2`: first return `D = H^2`, and `H`-closed

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section Main

variable {m a u : ℕ} [NeZero m]

theorem rel_all (hm : m = 2 ^ a * u) (hu : Odd u) (hm2 : 2 < m) (α : ℕ) (β : ℤ) :
    (∀ v ∈ cycleSubgroup m 3, (map^[α]) v = shiftZPow β v) ↔
      ∃ e : ℕ, α = 2 * e ∧ orderOf (4 : ZMod (3 * u)) ∣ e ∧ β ≡ (e : ℤ) [ZMOD 3] := by
  constructor
  · intro h
    rcases Nat.even_or_odd' α with ⟨e, rfl | rfl⟩
    · obtain ⟨h1, h2⟩ := (rel_even hm hu (by omega) e β).mp h
      exact ⟨e, rfl, (dvd_cN_iff_order hu e).mp h1, h2⟩
    · exact absurd h (rel_odd hm hu hm2 e β)
  · rintro ⟨e, rfl, h1, h2⟩
    exact (rel_even hm hu (by omega) e β).mpr ⟨(dvd_cN_iff_order hu e).mpr h1, h2⟩

/-- Length three, case `m > 2`. -/
theorem thm_three_gt (hm : m = 2 ^ a * u) (hu : Odd u) (hm2 : 2 < m) {w : ℕ}
    (hw : w = orderOf (4 : ZMod (3 * u))) :
    (∀ v ∈ cycleSubgroup m 3, (map^[2 * w]) v = shiftZPow (w : ℤ) v) ∧
    IsLeast {α : ℕ | 0 < α ∧ ∃ β : ℤ, ∀ v ∈ cycleSubgroup m 3, (map^[α]) v = shiftZPow β v}
      (2 * w) ∧
    (IsHClosed m 3 ↔ ¬ 3 ∣ w) ∧
    (IsWeaklyHClosed m 3 ↔ ¬ 3 ∣ w) ∧
    (¬ 3 ∣ w ↔ ¬ 3 ∣ u ∧ ¬ 3 ∣ orderOf (2 : ZMod u)) ∧
    (u = 1 → ¬ 3 ∣ w) := by
  have hwpos : 0 < w := hw ▸ order_pos hu
  have hrel := rel_all hm hu hm2
  have hw' : orderOf (4 : ZMod (3 * u)) = w := hw.symm
  simp only [hw'] at hrel
  have hfirst : ∀ v ∈ cycleSubgroup m 3, (map^[2 * w]) v = shiftZPow (w : ℤ) v :=
    (hrel (2 * w) (w : ℤ)).mpr ⟨w, rfl, dvd_rfl, Int.ModEq.refl _⟩
  have hnt : ¬ 3 ∣ w ↔ ¬ 3 ∣ u ∧ ¬ 3 ∣ orderOf (2 : ZMod u) := hw ▸ three_dvd_order_iff hu
  have hstrong : IsHClosed m 3 ↔ ¬ 3 ∣ w := by
    rw [isHClosed_iff_relation]
    constructor
    · rintro ⟨α, hα, h⟩
      have h' : ∀ v ∈ cycleSubgroup m 3, (map^[α]) v = shiftZPow 1 v := by
        intro v hv; rw [shiftZPow_one]; exact h v hv
      obtain ⟨e, rfl, ⟨j, hj⟩, hmod⟩ := (hrel α 1).mp h'
      intro h3
      have : 3 ∣ e := hj ▸ h3.mul_right j
      unfold Int.ModEq at hmod
      omega
    · intro h3
      refine ⟨2 * (w * w), by positivity, ?_⟩
      intro v hv
      rw [← shiftZPow_one]
      refine (hrel (2 * (w * w)) 1).mpr ⟨w * w, rfl, dvd_mul_right w w, ?_⟩ v hv
      have : w % 3 = 1 ∨ w % 3 = 2 := by omega
      have h2 : (w * w) % 3 = 1 := by rcases this with h | h <;> simp [Nat.mul_mod, h]
      generalize w * w = t at h2 ⊢
      unfold Int.ModEq
      omega
  refine ⟨hfirst, ⟨⟨by omega, w, hfirst⟩, ?_⟩, hstrong, ?_, hnt, ?_⟩
  · rintro α ⟨hα, β, h⟩
    obtain ⟨e, rfl, ⟨j, hj⟩, -⟩ := (hrel α β).mp h
    have he : 0 < e := by omega
    have : w ≤ e := Nat.le_of_dvd he ⟨j, hj⟩
    omega
  · rw [isWeaklyHClosed_iff_relation]
    constructor
    · rintro ⟨α, hα, β, hlo, hhi, hne, h⟩
      obtain ⟨e, rfl, ⟨j, hj⟩, hmod⟩ := (hrel α β).mp h
      intro h3
      have : 3 ∣ e := hj ▸ h3.mul_right j
      unfold Int.ModEq at hmod
      push_cast at hlo hhi
      omega
    · intro h3
      obtain ⟨α, hα, h⟩ := (isHClosed_iff_relation m 3).mp (hstrong.mpr h3)
      refine ⟨α, hα, 1, by norm_num, by norm_num, by norm_num, ?_⟩
      intro v hv; rw [shiftZPow_one]; exact h v hv
  · intro hu1
    subst hu1
    rw [hnt]
    refine ⟨by norm_num, ?_⟩
    have : orderOf (2 : ZMod 1) = 1 := orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
    rw [this]; norm_num

/-- Length three, case `m = 2`: the first return is `D = H^2`, and closure is strong. -/
theorem thm_three_two (hm : m = 2) :
    (∀ v ∈ cycleSubgroup m 3, map v = shiftZPow 2 v) ∧
    IsLeast {α : ℕ | 0 < α ∧ ∃ β : ℤ, ∀ v ∈ cycleSubgroup m 3, (map^[α]) v = shiftZPow β v} 1 ∧
    IsHClosed m 3 := by
  have hm' : m = 2 ^ 1 * 1 := by rw [hm]; norm_num
  have hfirst : ∀ v ∈ cycleSubgroup m 3, map v = shiftZPow 2 v := by
    intro v hv
    have hs := K3_fwd hm' v hv
    subst hm
    simp only [Nat.cast_one, one_mul] at hs
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rcases shiftZPow_three (2 : ℤ) v with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · rw [h, map_three]
      funext i
      unfold ssum at hs
      fin_cases i <;> simp
      · linear_combination hs - h2 (v 2)
      · linear_combination hs - h2 (v 0)
      · linear_combination hs - h2 (v 1)
  refine ⟨hfirst, ⟨⟨one_pos, 2, ?_⟩, fun α hα => hα.1⟩, ?_⟩
  · intro v hv; simpa using hfirst v hv
  · rw [isHClosed_iff_relation]
    refine ⟨2 * 1, by norm_num, ?_⟩
    intro v hv
    rw [← shiftZPow_one]
    exact ((rel_even hm' (by decide) (by omega) 1 1).mpr ⟨one_dvd _, Int.ModEq.refl _⟩) v hv

end Main

end DucciI
