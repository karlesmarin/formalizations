/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Four

/-!
# Ducci I: length four, odd modulus, first return

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. For
odd `m > 1`, the first return of `D` to the shift subgroup on `ℤ_m^4` is `D^(2E) = H^(E + 2δ)`, with
`E` the least positive exponent with `2^E = ±1`.

## Main results

* `DucciI.rel_iff_E`: classification of the relations `D^α = H^β` on `K(ℤ_m^4)` in terms of `E` and `δ`
* `DucciI.exists_E`: existence of the least positive `E` with `2^E ∈ {1, -1}`
* `DucciI.thm_four`: the first return `D^(2E) = H^(E + 2δ)` and the classification of closure for `m` odd `> 1`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section Thm

variable {m : ℕ} [NeZero m]

/-- Positive exponents `e` with `2^e ∈ {1, -1}` modulo `m`. -/
def pmSet (m : ℕ) : Set ℕ := {e | 0 < e ∧ ((2 : ZMod m) ^ e = 1 ∨ (2 : ZMod m) ^ e = -1)}

theorem pmSet_nonempty (hm : Odd m) : (pmSet m).Nonempty := by
  let u := (two_isUnit hm).unit
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  refine ⟨orderOf u, orderOf_pos_iff.mpr hfin, Or.inl ?_⟩
  have := congrArg Units.val (pow_orderOf_eq_one u)
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at this
  exact this

omit [NeZero m] in
theorem neg_one_ne_one (hm : Odd m) (hm1 : 1 < m) : (-1 : ZMod m) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have : (2 : ZMod m) = 1 - (-1) := by ring
    rw [this, h, sub_self]
  exact two_pow_ne_zero hm hm1 1 (by simpa using h2)

omit [NeZero m] in
theorem pm_mul (_hm : Odd m) (_hm1 : 1 < m) {E : ℕ} (hE : IsLeast (pmSet m) E) {e : ℕ}
    (he : e ∈ pmSet m) : ∃ j, 0 < j ∧ e = j * E := by
  have hEpos : 0 < E := hE.1.1
  have hEpm := hE.1.2
  set j := e / E with hj
  set r := e % E with hr
  have hdecomp : e = j * E + r := by
    rw [hj, hr]; exact (Nat.div_add_mod' e E).symm
  have hrlt : r < E := Nat.mod_lt _ hEpos
  have ht : ∃ t : ZMod m, ((2 : ZMod m) ^ E) ^ j = t ∧ (t = 1 ∨ t = -1) := by
    refine ⟨((2 : ZMod m) ^ E) ^ j, rfl, ?_⟩
    rcases hEpm with h | h <;> rw [h]
    · left; simp
    · rcases Nat.even_or_odd j with hev | hod
      · left; exact hev.neg_one_pow
      · right; exact hod.neg_one_pow
  obtain ⟨t, htdef, htpm⟩ := ht
  have hpow : (2 : ZMod m) ^ e = t * (2 : ZMod m) ^ r := by
    rw [hdecomp, pow_add, pow_mul', htdef]
  have hr0 : r = 0 := by
    by_contra hne
    have hrpos : 0 < r := Nat.pos_of_ne_zero hne
    have hrpm : r ∈ pmSet m := by
      refine ⟨hrpos, ?_⟩
      have h2 : (2 : ZMod m) ^ r = t * (2 : ZMod m) ^ e := by
        rw [hpow, ← mul_assoc]
        rcases htpm with h | h <;> rw [h] <;> ring
      rw [h2]
      rcases he.2 with h | h <;> rcases htpm with h' | h' <;> rw [h, h'] <;> simp
    exact absurd (hE.2 hrpm) (by omega)
  refine ⟨j, ?_, by rw [hdecomp, hr0, add_zero]⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · exfalso
    have := he.1
    rw [hdecomp, h0, hr0] at this
    simp at this
  · exact h0

theorem A_even {j k E : ℕ} (hk : j = k + k) :
    (j : ℤ) * ((E : ℤ) + 2) = (j : ℤ) * E + 4 * k := by
  subst hk; push_cast; ring

theorem A_odd {j k E : ℕ} (hk : j = 2 * k + 1) :
    (j : ℤ) * ((E : ℤ) + 2) = ((j : ℤ) * E + 2) + 4 * k := by
  subst hk; push_cast; ring

/-- Classification of the relations `D^α = H^β` on `K(ℤ_m^4)` (`m` odd `> 1`) in terms of `E` and `δ`: they are exactly `α = 2jE`, `β ≡ j(E + 2δ) (mod 4)`. -/
theorem rel_iff_E (hm : Odd m) (hm1 : 1 < m) {E : ℕ} (hE : IsLeast (pmSet m) E) (α : ℕ) (β : ℤ) :
    (∀ v ∈ cycleSubgroup m 4, (map^[α]) v = shiftZPow β v) ↔
      ∃ j : ℕ, α = 2 * j * E ∧
        β ≡ (j : ℤ) * ((E : ℤ) + 2 * (if (2 : ZMod m) ^ E = -1 then 1 else 0)) [ZMOD 4] := by
  have hne1 := neg_one_ne_one hm hm1
  rw [rel_iff_four hm hm1]
  constructor
  · rintro ⟨e, rfl, h⟩
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      refine ⟨0, by simp, ?_⟩
      rcases h with ⟨-, hb⟩ | ⟨h1, -⟩
      · simpa using hb
      · exfalso; exact hne1 (by simpa using h1.symm)
    · have hmem : e ∈ pmSet m := ⟨h0, h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
      obtain ⟨j, hj, rfl⟩ := pm_mul hm hm1 hE hmem
      refine ⟨j, by ring, ?_⟩
      have hEpm := hE.1.2
      rcases hEpm with hE1 | hE1
      · -- 2^E = 1
        have hp : (2 : ZMod m) ^ (j * E) = 1 := by rw [pow_mul', hE1, one_pow]
        rcases h with ⟨-, hb⟩ | ⟨hb1, -⟩
        · have : ¬ ((2 : ZMod m) ^ E = -1) := by rw [hE1]; exact fun h => hne1 h.symm
          simpa [this] using hb
        · exfalso; rw [hp] at hb1; exact hne1 hb1.symm
      · -- 2^E = -1
        have hp : (2 : ZMod m) ^ (j * E) = (-1) ^ j := by rw [pow_mul', hE1]
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · rcases h with ⟨-, hb⟩ | ⟨hb1, -⟩
          · simp only [hE1, ite_true]
            unfold Int.ModEq at hb ⊢
            push_cast at hb ⊢
            rw [A_even hk]
            omega
          · exfalso
            rw [hp, hk, ← two_mul, pow_mul] at hb1
            norm_num at hb1
            exact hne1 hb1.symm
        · rcases h with ⟨hb1, -⟩ | ⟨-, hb⟩
          · exfalso
            rw [hp, hk, pow_succ, pow_mul] at hb1
            norm_num at hb1
            exact hne1 hb1
          · simp only [hE1, ite_true]
            unfold Int.ModEq at hb ⊢
            push_cast at hb ⊢
            rw [A_odd hk]
            omega
  · rintro ⟨j, rfl, hb⟩
    refine ⟨j * E, by ring, ?_⟩
    rcases hE.1.2 with hE1 | hE1
    · left
      refine ⟨by rw [pow_mul', hE1, one_pow], ?_⟩
      have : ¬ ((2 : ZMod m) ^ E = -1) := by rw [hE1]; exact fun h => hne1 h.symm
      simpa [this] using hb
    · rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · left
        refine ⟨by rw [pow_mul', hE1, hk, ← two_mul, pow_mul]; norm_num, ?_⟩
        simp only [hE1, ite_true] at hb
        unfold Int.ModEq at hb ⊢
        push_cast at hb ⊢
        rw [A_even hk] at hb
        omega
      · right
        refine ⟨by rw [pow_mul', hE1, hk, pow_succ, pow_mul]; norm_num, ?_⟩
        simp only [hE1, ite_true] at hb
        unfold Int.ModEq at hb ⊢
        push_cast at hb ⊢
        rw [A_odd hk] at hb
        omega


/-- Existence of `E`, the least positive exponent with `2^E = ±1`. -/
theorem exists_E (hm : Odd m) : ∃ E, IsLeast (pmSet m) E := by
  classical
  exact ⟨Nat.find (pmSet_nonempty hm), Nat.find_spec (pmSet_nonempty hm),
    fun e he => Nat.find_min' (pmSet_nonempty hm) he⟩

/-- Length four, `m > 1` odd: with `E` the least positive exponent with `2^E ∈ {1, -1}` modulo `m` and `δ = 1` if `2^E = -1` (else `0`), the first return to the shift subgroup is `D^(2E) = H^(E + 2δ)`, together with the classification of closure. -/
theorem thm_four (hm : Odd m) (hm1 : 1 < m) {E δ : ℕ} (hE : IsLeast (pmSet m) E)
    (hδ : δ = if (2 : ZMod m) ^ E = -1 then 1 else 0) :
    (∀ v ∈ cycleSubgroup m 4, (map^[2 * E]) v = shiftZPow ((E : ℤ) + 2 * δ) v) ∧
    IsLeast {α : ℕ | 0 < α ∧ ∃ β : ℤ, ∀ v ∈ cycleSubgroup m 4, (map^[α]) v = shiftZPow β v}
      (2 * E) ∧
    (IsHClosed m 4 ↔ (E + 2 * δ) % 4 = 1 ∨ (E + 2 * δ) % 4 = 3) ∧
    (IsWeaklyHClosed m 4 ∧ ¬ IsHClosed m 4 ↔ (E + 2 * δ) % 4 = 2) ∧
    (¬ IsWeaklyHClosed m 4 ↔ (E + 2 * δ) % 4 = 0) := by
  have hEpos : 0 < E := hE.1.1
  have hcls : ∀ α β, (∀ v ∈ cycleSubgroup m 4, (map^[α]) v = shiftZPow β v) ↔
      ∃ j : ℕ, α = 2 * j * E ∧ β ≡ (j : ℤ) * (((E + 2 * δ : ℕ)) : ℤ) [ZMOD 4] := by
    intro α β
    rw [rel_iff_E hm hm1 hE]
    have : ((E : ℤ) + 2 * (if (2 : ZMod m) ^ E = -1 then 1 else 0)) = ((E + 2 * δ : ℕ) : ℤ) := by
      rw [hδ]; split_ifs <;> simp
    rw [this]
  have hfirst : ∀ v ∈ cycleSubgroup m 4, (map^[2 * E]) v = shiftZPow ((E : ℤ) + 2 * δ) v := by
    have := (hcls (2 * E) (((E + 2 * δ : ℕ)) : ℤ)).mpr ⟨1, by ring, by simp⟩
    intro v hv
    have h := this v hv
    rw [h]; push_cast; rfl
  have hstrong : IsHClosed m 4 ↔ (E + 2 * δ) % 4 = 1 ∨ (E + 2 * δ) % 4 = 3 := by
    rw [isHClosed_iff_relation]
    constructor
    · rintro ⟨α, hα, h⟩
      have h1 : ∀ v ∈ cycleSubgroup m 4, (map^[α]) v = shiftZPow 1 v := by
        intro v hv; rw [shiftZPow_one]; exact h v hv
      obtain ⟨j, -, hj⟩ := (hcls α 1).mp h1
      unfold Int.ModEq at hj
      rcases Nat.even_or_odd (E + 2 * δ) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso
        have : (j : ℤ) * ((E + 2 * δ : ℕ) : ℤ) = 2 * ((j : ℤ) * t) := by rw [ht]; push_cast; ring
        rw [this] at hj
        omega
      · omega
    · intro hc
      have hodd : Odd (E + 2 * δ) := by rw [Nat.odd_iff]; omega
      obtain ⟨t, ht⟩ := hodd
      refine ⟨2 * (E + 2 * δ) * E, ?_, ?_⟩
      · exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hEpos
      · intro v hv
        have := (hcls (2 * (E + 2 * δ) * E) 1).mpr ⟨E + 2 * δ, rfl, ?_⟩
        · rw [← shiftZPow_one]; exact this v hv
        · unfold Int.ModEq
          have : ((E + 2 * δ : ℕ) : ℤ) * ((E + 2 * δ : ℕ) : ℤ) = 4 * ((t : ℤ) * t + t) + 1 := by
            rw [ht]; push_cast; ring
          rw [this]; omega
  have hweak : IsWeaklyHClosed m 4 ↔ (E + 2 * δ) % 4 ≠ 0 := by
    rw [isWeaklyHClosed_iff_relation]
    constructor
    · rintro ⟨α, hα, β, hlo, hhi, hne, h⟩ hc0
      obtain ⟨j, -, hj⟩ := (hcls α β).mp h
      unfold Int.ModEq at hj
      obtain ⟨t, ht⟩ : ∃ t, E + 2 * δ = 4 * t := ⟨(E + 2 * δ) / 4, by omega⟩
      have : (j : ℤ) * ((E + 2 * δ : ℕ) : ℤ) = 4 * ((j : ℤ) * t) := by rw [ht]; push_cast; ring
      rw [this] at hj
      push_cast at hlo hhi
      omega
    · intro hc
      refine ⟨2 * E, by omega, (((E + 2 * δ : ℕ)) : ℤ) % 4, by omega, by omega, by omega, ?_⟩
      intro v hv
      have := (hcls (2 * E) ((((E + 2 * δ : ℕ)) : ℤ) % 4)).mpr ⟨1, by ring, ?_⟩
      · exact this v hv
      · unfold Int.ModEq; omega
  refine ⟨hfirst, ⟨⟨by omega, ((E : ℤ) + 2 * δ), hfirst⟩, ?_⟩, hstrong, ?_, ?_⟩
  · rintro α ⟨hα, β, h⟩
    obtain ⟨j, hj, -⟩ := (hcls α β).mp h
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp at hj; omega
      · exact h0
    rw [hj]
    calc 2 * E = 2 * 1 * E := by ring
      _ ≤ 2 * j * E := by gcongr
  · rw [hweak, hstrong]; omega
  · rw [hweak]; omega

end Thm

end DucciI
