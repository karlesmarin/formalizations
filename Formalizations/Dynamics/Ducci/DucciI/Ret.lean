/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Crit
public import Formalizations.Dynamics.Ducci.DucciI.FourThm

/-!
# Ducci I: relations on the cyclic part and first returns

The relations `D^α = H^β` on the cyclic part `K(ℤ_m^n)` and the set `retSet` of positive exponents
`α` with `D^α` a power of `H`. The relations are closed under addition, subtraction and
multiplication; the first return divides every return exponent and the universal period; relations
descend from `ℤ_m` to `ℤ_q` for `q ∣ m`.

## Main results

* `DucciI.Rel`: the relation `D^α = H^β` on `K(ℤ_m^n)`
* `DucciI.retSet`: the positive exponents `α` with `D^α` a power of `H` on `K`
* `DucciI.first_dvd`: the first return divides every return exponent
* `DucciI.first_dvd_maxPer`: the first return divides the universal period
* `DucciI.rel_cast`: relations descend from `ℤ_m` to `ℤ_q` when `q ∣ m`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345
open scoped ArithmeticFunction.Omega

namespace DucciI

/-- `D^α = H^β` on the cyclic part `K(ℤ_m^n)`. -/
def Rel (m n : ℕ) [NeZero m] (α : ℕ) (β : ℤ) : Prop :=
  ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v

/-- Positive exponents `α` with `D^α` a power of `H` on `K(ℤ_m^n)`; its least element is the
first return to the shift subgroup. -/
def retSet (m n : ℕ) [NeZero m] : Set ℕ := {α | 0 < α ∧ ∃ β : ℤ, Rel m n α β}

section Generic

variable {m n : ℕ} [NeZero m]

theorem map_iterate_mem {v : Fin n → ZMod m} (hv : v ∈ cycleSubgroup m n) (k : ℕ) :
    (map^[k]) v ∈ cycleSubgroup m n := by
  rw [mem_cycleSubgroup_iff_iterate_maxPer_eq] at hv ⊢
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hv]

theorem rel_zero_iff (α : ℕ) : Rel m n α 0 ↔ maxPer m n ∣ α := by
  rw [← relation_id_iff_maxPer_dvd]
  simp only [Rel, shiftZPow_zero]

theorem rel_maxPer : Rel m n (maxPer m n) 0 := (rel_zero_iff _).mpr dvd_rfl

theorem rel_add {α α' : ℕ} {β β' : ℤ} (h : Rel m n α β) (h' : Rel m n α' β') :
    Rel m n (α + α') (β + β') := by
  intro v hv
  rw [Function.iterate_add_apply, h' v hv, map_iterate_shiftZPow, h v hv, shiftZPow_comm,
    ← shiftZPow_add]

theorem rel_mul {α : ℕ} {β : ℤ} (h : Rel m n α β) (k : ℕ) : Rel m n (k * α) (k * β) := by
  induction k with
  | zero =>
    intro v _
    simp
  | succ k ih =>
    have := rel_add ih h
    rw [show (k + 1) * α = k * α + α by ring]
    rw [show ((k + 1 : ℕ) : ℤ) * β = (k : ℤ) * β + β by push_cast; ring]
    exact this

theorem rel_congr {α : ℕ} {β β' : ℤ} (hβ : β ≡ β' [ZMOD n]) (h : Rel m n α β) :
    Rel m n α β' := by
  intro v hv
  rw [h v hv, shiftZPow_eq_of_modEq hβ]

/-- `D^α'` is onto `K`: every `v ∈ K` is `D^α' w` with `w ∈ K`. -/
theorem exists_preimage {v : Fin n → ZMod m} (hv : v ∈ cycleSubgroup m n) (α' : ℕ) :
    ∃ w ∈ cycleSubgroup m n, (map^[α']) w = v := by
  have hP := maxPer_pos m n
  refine ⟨(map^[maxPer m n * α' - α']) v, map_iterate_mem hv _, ?_⟩
  rw [← Function.iterate_add_apply]
  have hle : α' ≤ maxPer m n * α' := Nat.le_mul_of_pos_left α' hP
  rw [Nat.add_sub_cancel' hle, Function.iterate_mul]
  exact Function.iterate_fixed ((mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv) α'

theorem rel_sub {α α' : ℕ} {β β' : ℤ} (hle : α' ≤ α) (h : Rel m n α β) (h' : Rel m n α' β') :
    Rel m n (α - α') (β - β') := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := exists_preimage hv α'
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, h w hw, h' w hw, ← shiftZPow_add]
  congr 1
  ring

/-- Two relations with the same `α` give `H^(β - β') = I` on `K`. -/
theorem rel_shift_eq {α : ℕ} {β β' : ℤ} (h : Rel m n α β) (h' : Rel m n α β') :
    Rel m n 0 (β - β') := by
  have := rel_sub le_rfl h h'
  simpa using this

/-- Given one relation `D^a₀ = H^β₀`, the relations with the same shift are exactly the
`α ≡ a₀ (mod P)`. -/
theorem rel_iff_modEq {a₀ : ℕ} {β₀ : ℤ} (h₀ : Rel m n a₀ β₀) (α : ℕ) :
    Rel m n α β₀ ↔ α ≡ a₀ [MOD maxPer m n] := by
  constructor
  · intro h
    rcases le_total a₀ α with hle | hle
    · have := rel_sub hle h h₀
      rw [sub_self, rel_zero_iff] at this
      exact ((Nat.modEq_iff_dvd' hle).mpr this).symm
    · have := rel_sub hle h₀ h
      rw [sub_self, rel_zero_iff] at this
      exact (Nat.modEq_iff_dvd' hle).mpr this
  · intro h
    rcases le_total a₀ α with hle | hle
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
      have h1 : Rel m n (maxPer m n * k) 0 := (rel_zero_iff _).mpr (dvd_mul_right _ _)
      have := rel_add h₀ h1
      rw [add_zero, ← hk, Nat.add_sub_cancel' hle] at this
      exact this
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h
      have h1 : Rel m n (maxPer m n * k) 0 := (rel_zero_iff _).mpr (dvd_mul_right _ _)
      rw [← hk] at h1
      have := rel_sub (Nat.sub_le a₀ α) h₀ h1
      rw [sub_zero, Nat.sub_sub_self hle] at this
      exact this

theorem maxPer_mem_retSet : maxPer m n ∈ retSet m n := ⟨maxPer_pos m n, 0, rel_maxPer⟩

theorem exists_first (m n : ℕ) [NeZero m] : ∃ a, IsLeast (retSet m n) a := by
  classical
  have hne : ∃ a, a ∈ retSet m n := ⟨_, maxPer_mem_retSet⟩
  exact ⟨Nat.find hne, Nat.find_spec hne, fun b hb => Nat.find_min' hne hb⟩

/-- The first return divides every exponent `α` with `D^α ∈ ⟨H⟩`. -/
theorem first_dvd {a : ℕ} (ha : IsLeast (retSet m n) a) {α : ℕ} {β : ℤ} (h : Rel m n α β) :
    a ∣ α := by
  obtain ⟨⟨hapos, b, hb⟩, hmin⟩ := ha
  have h1 := rel_mul hb (α / a)
  have hle : α / a * a ≤ α := Nat.div_mul_le_self α a
  have h2 := rel_sub hle h h1
  have hmod : α - α / a * a = α % a := by
    have := Nat.div_add_mod' α a
    omega
  rw [hmod] at h2
  by_contra hnd
  have hpos : 0 < α % a := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have := hmin ⟨hpos, _, h2⟩
  have := Nat.mod_lt α hapos
  omega

theorem first_dvd_maxPer {a : ℕ} (ha : IsLeast (retSet m n) a) : a ∣ maxPer m n :=
  first_dvd ha rel_maxPer

end Generic

section Cast

variable {q m n : ℕ} [NeZero q] [NeZero m]

/-- Reduction `ℤ_m → ℤ_q` (`q ∣ m`) maps `K(ℤ_m^n)` onto `K(ℤ_q^n)`. -/
theorem castK_surj (hd : q ∣ m) {w : Fin n → ZMod q} (hw : w ∈ cycleSubgroup q n) :
    ∃ v ∈ cycleSubgroup m n, castTuple hd v = w := by
  set N := n * Ω m + n * Ω q
  have hq : w ∈ {x | ∃ y, (map^[N]) y = x} := by
    rw [lem_stable q n N (by omega)]; exact hw
  obtain ⟨y, rfl⟩ := hq
  obtain ⟨y', rfl⟩ := castTuple_surjective (n := n) hd y
  refine ⟨(map^[N]) y', ?_, (map_iterate_castTuple hd N y').symm⟩
  have : (map^[N]) y' ∈ {x | ∃ y, (map^[N]) y = x} := ⟨y', rfl⟩
  rw [lem_stable m n N (by omega)] at this
  exact this

/-- Relations descend from `ℤ_m` to `ℤ_q` when `q ∣ m`. -/
theorem rel_cast (hd : q ∣ m) {α : ℕ} {β : ℤ} (h : Rel m n α β) : Rel q n α β := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := castK_surj hd hw
  rw [map_iterate_castTuple, h v hv, shiftZPow_castTuple]

theorem maxPer_dvd_of_dvd (hd : q ∣ m) : maxPer q n ∣ maxPer m n :=
  (rel_zero_iff _).mp (rel_cast hd rel_maxPer)

end Cast

end DucciI
