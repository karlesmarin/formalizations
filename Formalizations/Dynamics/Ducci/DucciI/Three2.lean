/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Three1
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Ducci I: length three, the cyclic part and the relations

For `m = 2^a u` with `u` odd, the cyclic part of `ℤ_m^3` is `{v | u · Σ v = 0}`, and relations
`D^α = H^β` on it are characterized by `u ∣ (4^e-1)/3` and `β ≡ e (mod 3)` when `α = 2e`, and
impossible for odd `α` unless `m = 2`.

## Main results

* `DucciI.K3_fwd`: `v ∈ K(ℤ_m^3)` implies `u · Σ v = 0`
* `DucciI.K3_bwd`: `u · Σ v = 0` implies `v ∈ K(ℤ_m^3)`, for `u` odd
* `DucciI.rel_even`: relations with even `α = 2e` on `K(ℤ_m^3)`
* `DucciI.rel_odd`: relations with odd `α` on `K(ℤ_m^3)`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section K3

variable {m a u : ℕ} [NeZero m]

/-- `v ∈ K(ℤ_m^3)` with `m = 2^a u` implies `u · Σ v = 0`. -/
theorem K3_fwd (hm : m = 2 ^ a * u) (v : Fin 3 → ZMod m) (hv : v ∈ cycleSubgroup m 3) :
    (u : ZMod m) * ssum v = 0 := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq] at hv
  obtain ⟨k, hk, h⟩ := hv
  have h1 := congrArg ssum h
  rw [ssum_map_iter] at h1
  obtain ⟨S, hs⟩ : ∃ S : ℕ, ssum v = (S : ZMod m) := ⟨_, (ZMod.natCast_zmod_val _).symm⟩
  rw [hs] at h1 ⊢
  have h2 : ((S : ℕ) : ZMod m) = ((2 ^ k * S : ℕ) : ZMod m) := by push_cast; exact h1.symm
  have h3 : S ≡ 2 ^ k * S [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
  have hle : S ≤ 2 ^ k * S := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : m ∣ 2 ^ k * S - S := (Nat.modEq_iff_dvd' hle).mp h3
  have h5 : 2 ^ k * S - S = (2 ^ k - 1) * S := by rw [Nat.sub_mul, one_mul]
  rw [h5] at h4
  have h6 : 2 ^ a ∣ (2 ^ k - 1) * S := (Dvd.intro u hm.symm).trans h4
  have hcop : Nat.Coprime (2 ^ a) (2 ^ k - 1) := by
    apply Nat.Coprime.pow_left
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h2k : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
    have hp : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
    have h7 : 2 ^ (k' + 1) - 1 = 2 * (2 ^ k' - 1) + 1 := by omega
    rw [Nat.succ_eq_add_one, h7]
    exact (odd_two_mul_add_one _).coprime_two_left
  have h7 : 2 ^ a ∣ S := hcop.dvd_of_dvd_mul_left h6
  obtain ⟨t, ht⟩ := h7
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨t, by rw [hm, ht]; ring⟩

/-- Converse (for `u` odd): `u · Σ v = 0` implies `v ∈ K`. -/
theorem K3_bwd (_hm : m = 2 ^ a * u) (hu : Odd u) (v : Fin 3 → ZMod m)
    (h : (u : ZMod m) * ssum v = 0) : v ∈ cycleSubgroup m 3 := by
  have hu0 : 0 < u := hu.pos
  have hc : Nat.Coprime 4 (3 * u) := by
    apply Nat.Coprime.mul_right (by decide)
    have : Nat.Coprime 2 u := hu.coprime_two_left
    simpa using Nat.Coprime.pow_left 2 this
  set f := 3 * Nat.totient (3 * u) with hf
  have hfpos : 0 < f := by
    have : 0 < Nat.totient (3 * u) := Nat.totient_pos.mpr (by omega)
    omega
  have h4 : 4 ^ Nat.totient (3 * u) ≡ 1 [MOD 3 * u] := Nat.ModEq.pow_totient hc
  have h5 : 4 ^ f ≡ 1 [MOD 3 * u] := by
    rw [hf, pow_mul']
    simpa using h4.pow 3
  have h1 : 1 ≤ 4 ^ f := Nat.one_le_pow _ _ (by norm_num)
  have h6 : 3 * u ∣ 4 ^ f - 1 := (Nat.modEq_iff_dvd' h1).mp h5.symm
  rw [← three_mul_cN, mul_comm 3 u] at h6
  have h7 : u ∣ cN f := by
    have : 3 * u ∣ 3 * cN f := by rw [mul_comm 3 u] at *; simpa [mul_comm] using h6
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  obtain ⟨c', hc'⟩ := h7
  apply mem_cycleSubgroup_of_iterate_eq (k := 2 * f) (by omega)
  rw [map_iterate_two_three, hf, shift_iterate_three_mul]
  have : (cN f : ZMod m) * ssum v = 0 := by
    rw [hc']; push_cast; linear_combination (c' : ZMod m) * h
  rw [this, zero_smul, add_zero]

end K3

/-- Test vector `(1,-1,0)`. -/
def vA (m : ℕ) : Fin 3 → ZMod m := ![1, -1, 0]

/-- Test vector `(2^a,0,0)`. -/
def vB (m a : ℕ) : Fin 3 → ZMod m := ![(2 : ZMod m) ^ a, 0, 0]

section Rel

variable {m a u : ℕ} [NeZero m]

omit [NeZero m] in
theorem vA_ssum : ssum (vA m) = 0 := by simp [ssum, vA]

omit [NeZero m] in
theorem vB_ssum : ssum (vB m a) = (2 : ZMod m) ^ a := by simp [ssum, vB]

theorem vA_mem (hm : m = 2 ^ a * u) (hu : Odd u) : vA m ∈ cycleSubgroup m 3 :=
  K3_bwd hm hu _ (by rw [vA_ssum, mul_zero])

theorem vB_mem (hm : m = 2 ^ a * u) (hu : Odd u) : vB m a ∈ cycleSubgroup m 3 := by
  apply K3_bwd hm hu
  rw [vB_ssum]
  have : ((2 ^ a * u : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  push_cast at this
  linear_combination this

omit [NeZero m] in
theorem vA_inj (hm2 : 2 ≤ m) (j k : ℤ) (h : shiftZPow j (vA m) = shiftZPow k (vA m)) :
    j % 3 = k % 3 := by
  have : Fact (1 < m) := ⟨hm2⟩
  rcases shiftZPow_three j (vA m) with ⟨hj, hA⟩ | ⟨hj, hA⟩ | ⟨hj, hA⟩ <;>
  rcases shiftZPow_three k (vA m) with ⟨hk, hB⟩ | ⟨hk, hB⟩ | ⟨hk, hB⟩ <;>
  rw [hA, hB] at h <;>
  first
  | omega
  | (exfalso
     have e0 := congrFun h 0
     have e1 := congrFun h 1
     have e2 := congrFun h 2
     simp [vA] at e0 e1 e2)

theorem rel_even (hm : m = 2 ^ a * u) (hu : Odd u) (hm2 : 2 ≤ m) (e : ℕ) (β : ℤ) :
    (∀ v ∈ cycleSubgroup m 3, (map^[2 * e]) v = shiftZPow β v) ↔
      u ∣ cN e ∧ β ≡ (e : ℤ) [ZMOD 3] := by
  have : Fact (1 < m) := ⟨hm2⟩
  constructor
  · intro h
    have hA := h _ (vA_mem hm hu)
    rw [map_iterate_two_three, vA_ssum, mul_zero, zero_smul, add_zero, ← shiftZPow_ofNat] at hA
    have hb : β ≡ (e : ℤ) [ZMOD 3] := (vA_inj hm2 _ _ hA).symm
    refine ⟨?_, hb⟩
    have hB := h _ (vB_mem hm hu)
    rw [map_iterate_two_three, vB_ssum, ← shiftZPow_ofNat,
      shiftZPow_eq_of_modEq (n := 3) (a := β) (b := (e : ℤ)) (by exact_mod_cast hb) (vB m a)] at hB
    have h3 : ((cN e : ZMod m) * 2 ^ a) • c3 m = 0 := by
      apply add_left_cancel (a := shiftZPow (e : ℤ) (vB m a))
      rw [add_zero]; exact hB
    have h4 := congrFun h3 0
    simp [c3] at h4
    have h5 : ((cN e * 2 ^ a : ℕ) : ZMod m) = 0 := by push_cast; exact h4
    rw [ZMod.natCast_eq_zero_iff, hm] at h5
    have h6 : 2 ^ a * u ∣ 2 ^ a * cN e := by rwa [mul_comm (cN e)] at h5
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h6
  · rintro ⟨⟨c', hc'⟩, hb⟩ v hv
    have hcN : (cN e : ZMod m) * ssum v = 0 := by
      rw [hc']; push_cast; linear_combination (c' : ZMod m) * K3_fwd hm v hv
    rw [map_iterate_two_three, hcN, zero_smul, add_zero, ← shiftZPow_ofNat]
    exact shiftZPow_eq_of_modEq (n := 3) (by exact_mod_cast hb.symm) v

theorem rel_odd (hm : m = 2 ^ a * u) (hu : Odd u) (hm2 : 2 < m) (e : ℕ) (β : ℤ) :
    ¬ (∀ v ∈ cycleSubgroup m 3, (map^[2 * e + 1]) v = shiftZPow β v) := by
  have : Fact (1 < m) := ⟨by omega⟩
  intro h
  have h2 : (2 : ZMod m) ≠ 0 := by
    intro h0
    have : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h11 : (1 : ZMod m) ≠ -1 := by
    intro h0; apply h2; linear_combination h0
  have h11' : (-1 : ZMod m) ≠ 1 := fun h0 => h11 h0.symm
  have hA := h _ (vA_mem hm hu)
  rw [Function.iterate_succ_apply', map_iterate_two_three, vA_ssum, mul_zero, zero_smul, add_zero,
    ← shiftZPow_ofNat] at hA
  have hmv : map (shiftZPow (e : ℤ) (vA m)) = shiftZPow (e : ℤ) (map (vA m)) := by
    simpa using map_iterate_shiftZPow 1 (e : ℤ) (vA m)
  rw [hmv] at hA
  have hD : map (vA m) = ![0, -1, 1] := by
    rw [map_three]; simp [vA]
  rw [hD] at hA
  rcases shiftZPow_three (e : ℤ) (![0, -1, 1] : Fin 3 → ZMod m) with ⟨hj, hA1⟩ | ⟨hj, hA1⟩ | ⟨hj, hA1⟩ <;>
  rcases shiftZPow_three β (vA m) with ⟨hk, hB⟩ | ⟨hk, hB⟩ | ⟨hk, hB⟩ <;>
  rw [hA1, hB] at hA <;>
  (have e0 := congrFun hA 0
   have e1 := congrFun hA 1
   have e2 := congrFun hA 2
   simp [vA, h11, h11'] at e0 e1 e2)

end Rel

end DucciI
