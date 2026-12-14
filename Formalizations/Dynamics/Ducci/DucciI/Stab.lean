/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Cyc
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.GroupTheory.Index

/-!
# Ducci I: stabilized images of D on tuples

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. The
images `D^k(ℤ_m^n)` stabilize at `N = n Ω(m)` and equal the cyclic part `K` (tuple version).

## Main results

* `DucciI.imgD`: the image `D^k(ℤ_m^n)` as a subgroup
* `DucciI.lem_stable_group`: `K = D^N(ℤ_m^n)` for `N = n Ω(m)`, on tuples
* `DucciI.lem_stable`: `K = D^N(ℤ_m^n)` and the image is stable for every `N' ≥ N`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345
open scoped ArithmeticFunction.Omega

namespace DucciI

section Stable

variable {m n : ℕ}

/-- Stabilized image: `imgD k = D^k(ℤ_m^n)` as a subgroup. -/
noncomputable def imgD (m n : ℕ) : ℕ → AddSubgroup (Fin n → ZMod m)
  | 0 => ⊤
  | k + 1 => (imgD m n k).map (mapAddMonoidHom (R := ZMod m) (n := n))

theorem mem_imgD_iff (k : ℕ) (x : Fin n → ZMod m) :
    x ∈ imgD m n k ↔ ∃ y, (map^[k]) y = x := by
  induction k generalizing x with
  | zero => simp [imgD]
  | succ k ih =>
    simp only [imgD, AddSubgroup.mem_map, mapAddMonoidHom_apply, ih]
    constructor
    · rintro ⟨z, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, by rw [Function.iterate_succ_apply']⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(map^[k]) y, ⟨y, rfl⟩, by rw [Function.iterate_succ_apply']⟩

theorem imgD_succ_le (k : ℕ) : imgD m n (k + 1) ≤ imgD m n k := by
  induction k with
  | zero => exact le_top
  | succ k ih => exact AddSubgroup.map_mono ih

theorem imgD_stab {k : ℕ} (h : imgD m n (k + 1) = imgD m n k) (j : ℕ) :
    imgD m n (k + j) = imgD m n k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have : imgD m n (k + j + 1) = (imgD m n (k + j)).map mapAddMonoidHom := rfl
    rw [← add_assoc, this, ih]
    exact h

theorem natCard_imgD_zero [NeZero m] : Nat.card (imgD m n 0) = m ^ n := by
  simp [imgD, Nat.card_eq_fintype_card]

theorem cardFactors_lt_of_lt {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) (hne : a ≠ b) :
    Ω a < Ω b := by
  obtain ⟨c, rfl⟩ := hdvd
  have ha : a ≠ 0 := by rintro rfl; simp at hb
  have hc : c ≠ 0 := by rintro rfl; simp at hb
  have hc1 : c ≠ 1 := by rintro rfl; simp at hne
  rw [ArithmeticFunction.cardFactors_mul ha hc]
  have : 0 < Ω c := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  omega

theorem exists_stab (m n : ℕ) [NeZero m] :
    ∃ k ≤ n * Ω m, imgD m n (k + 1) = imgD m n k := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have key : ∀ k, k ≤ n * Ω m + 1 → Ω (Nat.card (imgD m n k)) + k ≤ n * Ω m := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [natCard_imgD_zero, ArithmeticFunction.cardFactors_pow]
      omega
    | succ k ih =>
      intro hk
      have h0 := ih (by omega)
      have hne := hcon k (by omega)
      have hlt : imgD m n (k + 1) < imgD m n k := lt_of_le_of_ne (imgD_succ_le k) hne
      have hdvd : Nat.card (imgD m n (k + 1)) ∣ Nat.card (imgD m n k) :=
        AddSubgroup.card_dvd_of_le hlt.le
      have hcne : Nat.card (imgD m n (k + 1)) ≠ Nat.card (imgD m n k) := by
        intro heq
        exact hne (AddSubgroup.eq_of_le_of_card_ge hlt.le heq.ge)
      have hpos : Nat.card (imgD m n k) ≠ 0 := Nat.card_pos.ne'
      have := cardFactors_lt_of_lt hpos hdvd hcne
      omega
  have := key (n * Ω m + 1) le_rfl
  omega


/-- A fixed point of `map^[k]` (with `k > 0`) lies in `K`. -/
theorem mem_cycleSubgroup_of_iterate_eq [NeZero m] {v : Fin n → ZMod m} {k : ℕ} (hk : 0 < k)
    (h : (map^[k]) v = v) : v ∈ cycleSubgroup m n := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  exact ⟨k, hk, h⟩

/-- Tuple part: `K = D^N(ℤ_m^n)` for `N = n Ω(m)`. -/
theorem lem_stable_group (m n : ℕ) [NeZero m] :
    imgD m n (n * Ω m) = cycleSubgroup m n := by
  obtain ⟨k, hk, hst⟩ := exists_stab m n
  set N := n * Ω m with hN
  have h1 : imgD m n N = imgD m n k := by
    have := imgD_stab hst (N - k)
    rwa [Nat.add_sub_cancel' hk] at this
  have h2 : imgD m n (N + 1) = imgD m n N := by
    have := imgD_stab hst (N + 1 - k)
    rw [Nat.add_sub_cancel' (by omega)] at this
    rw [this, h1]
  apply le_antisymm
  · intro w hw
    set S : Set (Fin n → ZMod m) := ((imgD m n N : AddSubgroup (Fin n → ZMod m)) : Set (Fin n → ZMod m)) with hS
    have hmaps : ∀ x ∈ S, map x ∈ S := by
      intro x hx
      have : map x ∈ imgD m n (N + 1) := by
        change map x ∈ (imgD m n N).map mapAddMonoidHom
        exact ⟨x, hx, rfl⟩
      rw [h2] at this
      exact this
    let g : S → S := fun x => ⟨map x.1, hmaps x.1 x.2⟩
    have hgs : Function.Surjective g := by
      rintro ⟨y, hy⟩
      have : y ∈ imgD m n (N + 1) := by rw [h2]; exact hy
      change y ∈ (imgD m n N).map mapAddMonoidHom at this
      obtain ⟨z, hz, hzy⟩ := this
      exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
    have hgi : Function.Injective g := Finite.injective_iff_surjective.mpr hgs
    obtain ⟨j, hj, hjw⟩ := periodic_of_injective hgi ⟨w, hw⟩
    have hcoe : ∀ (j : ℕ) (x : S), ((g^[j]) x : Fin n → ZMod m) = (map^[j]) x.1 := by
      intro j
      induction j with
      | zero => intro x; rfl
      | succ j ih =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    refine mem_cycleSubgroup_of_iterate_eq hj ?_
    have := congrArg Subtype.val hjw
    rw [hcoe] at this
    exact this
  · intro v hv
    have hfix : (map^[maxPer m n]) v = v := (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv
    rw [mem_imgD_iff]
    have hpos := maxPer_pos m n
    have hle : N ≤ maxPer m n * N := Nat.le_mul_of_pos_left N hpos
    refine ⟨(map^[maxPer m n * N - N]) v, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, Function.iterate_mul]
    exact Function.iterate_fixed hfix N

/-- `K(ℤ_m^n) = D^N(ℤ_m^n)` with `N = n Ω(m)`; moreover the image is stable for every `N' ≥ N` (the case `N' = N` is the usual statement). -/
theorem lem_stable (m n : ℕ) [NeZero m] :
    ∀ N' ≥ n * Ω m, {x | ∃ y, (map^[N']) y = x} = (cycleSubgroup m n : Set (Fin n → ZMod m)) := by
  intro N' hN'
  have hgrp : imgD m n (n * Ω m) = cycleSubgroup m n := lem_stable_group m n
  obtain ⟨k, hk, hst⟩ := exists_stab m n
  have h1 : imgD m n N' = imgD m n k := by
    have := imgD_stab hst (N' - k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  have h0 : imgD m n (n * Ω m) = imgD m n k := by
    have := imgD_stab hst (n * Ω m - k)
    rwa [Nat.add_sub_cancel' hk] at this
  ext x
  have := mem_imgD_iff (m := m) (n := n) N' x
  rw [Set.mem_ofPred_eq, ← this, h1, ← h0, hgrp]
  rfl

end Stable

end DucciI
