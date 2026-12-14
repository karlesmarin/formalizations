/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.NormNum.DivMod

/-!
# Ducci V: the four conditions on a list of ten indices

For a prime `p ∤ 90` and a length `n ∣ 90`, `I n` is the index of the subgroup of realised shifts.
This module states the four conditions that classify the lists
`(I₃, I₅, I₆, I₉, I₁₀, I₁₅, I₁₈, I₃₀, I₄₅, I₉₀)` occurring as profiles (divisibility `I n ∣ n` and
`I d ∣ I n` for `d ∣ n`; the two conditions on the 3-adic valuations; the equality of the 5-adic
valuations), a function with prescribed values at the ten lengths, and the reduction of the
divisibility conditions to the covering relations of the divisor lattice.

## Main results

* `DucciV.Cond`: the four conditions on `I : ℕ → ℕ`, read at the lengths `3, 5, 6, 9, 10, 15, 18, 30, 45, 90`
* `DucciV.ofTuple`: the function with prescribed values at the ten lengths
* `DucciV.cond_iff`: the conditions on a tuple, with the divisibility conditions reduced to the covering relations of the divisor lattice

## References

* C. Marín, *Ducci's last shift. What the divisors of 90 reveal*, preprint (2026), no DOI yet; Lemma `lem:filas` (definitions of the profile and of the conditions of Theorem `thm:main`).
-/

@[expose] public section

namespace DucciV

/-- The ten lengths `n ∣ 90`, `n ∉ {1, 2}`, in the order of the paper. -/
def lengths : List ℕ := [3, 5, 6, 9, 10, 15, 18, 30, 45, 90]

/-- The four conditions of Theorem `thm:main` on a list of indices `I`, read at the ten lengths. -/
def Cond (I : ℕ → ℕ) : Prop :=
  (∀ n ∈ lengths, I n ∣ n) ∧
  (∀ d ∈ lengths, ∀ n ∈ lengths, d ∣ n → I d ∣ I n) ∧
  (padicValNat 3 (I 9) < padicValNat 3 (I 18) →
    padicValNat 3 (I 6) < padicValNat 3 (I 18) ∧
      padicValNat 3 (I 18) ≤ 1 + max (padicValNat 3 (I 6)) (padicValNat 3 (I 9))) ∧
  (max (padicValNat 3 (I 18)) (padicValNat 3 (I 45)) < padicValNat 3 (I 90) →
    padicValNat 3 (I 30) = 1) ∧
  padicValNat 5 (I 90) = max (padicValNat 5 (I 30)) (padicValNat 5 (I 45))

instance (I : ℕ → ℕ) : Decidable (Cond I) := by unfold Cond; infer_instance

/-- The list `(I₃, I₅, I₆, I₉, I₁₀, I₁₅, I₁₈, I₃₀, I₄₅, I₉₀)` as a function on `ℕ`. -/
def ofTuple (a b c d e f g h i j : ℕ) : ℕ → ℕ := fun n =>
  if n = 3 then a else if n = 5 then b else if n = 6 then c else if n = 9 then d
  else if n = 10 then e else if n = 15 then f else if n = 18 then g else if n = 30 then h
  else if n = 45 then i else if n = 90 then j else 0

@[simp] theorem ofTuple_3 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 3 = a := by
  simp [ofTuple]

@[simp] theorem ofTuple_5 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 5 = b := by
  simp [ofTuple]

@[simp] theorem ofTuple_6 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 6 = c := by
  simp [ofTuple]

@[simp] theorem ofTuple_9 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 9 = d := by
  simp [ofTuple]

@[simp] theorem ofTuple_10 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 10 = e := by
  simp [ofTuple]

@[simp] theorem ofTuple_15 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 15 = f := by
  simp [ofTuple]

@[simp] theorem ofTuple_18 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 18 = g := by
  simp [ofTuple]

@[simp] theorem ofTuple_30 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 30 = h := by
  simp [ofTuple]

@[simp] theorem ofTuple_45 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 45 = i := by
  simp [ofTuple]

@[simp] theorem ofTuple_90 (a b c d e f g h i j : ℕ) : ofTuple a b c d e f g h i j 90 = j := by
  simp [ofTuple]

theorem cond_iff (a b c d e f g h i j : ℕ) :
    Cond (ofTuple a b c d e f g h i j) ↔
      (a ∣ 3 ∧ b ∣ 5 ∧ c ∣ 6 ∧ d ∣ 9 ∧ e ∣ 10 ∧ f ∣ 15 ∧ g ∣ 18 ∧ h ∣ 30 ∧ i ∣ 45 ∧ j ∣ 90) ∧
      (a ∣ c ∧ a ∣ d ∧ a ∣ f ∧ b ∣ e ∧ b ∣ f ∧ c ∣ g ∧ c ∣ h ∧ d ∣ g ∧ d ∣ i ∧ e ∣ h ∧
        f ∣ h ∧ f ∣ i ∧ g ∣ j ∧ h ∣ j ∧ i ∣ j) ∧
      (padicValNat 3 d < padicValNat 3 g →
        padicValNat 3 c < padicValNat 3 g ∧
          padicValNat 3 g ≤ 1 + max (padicValNat 3 c) (padicValNat 3 d)) ∧
      (max (padicValNat 3 g) (padicValNat 3 i) < padicValNat 3 j → padicValNat 3 h = 1) ∧
      padicValNat 5 j = max (padicValNat 5 h) (padicValNat 5 i) := by
  constructor
  · rintro ⟨hA, hB, h2, h3, h4⟩
    have a3 := hA 3 (by simp [lengths])
    simp only [ofTuple_3] at a3
    have a5 := hA 5 (by simp [lengths])
    simp only [ofTuple_5] at a5
    have a6 := hA 6 (by simp [lengths])
    simp only [ofTuple_6] at a6
    have a9 := hA 9 (by simp [lengths])
    simp only [ofTuple_9] at a9
    have a10 := hA 10 (by simp [lengths])
    simp only [ofTuple_10] at a10
    have a15 := hA 15 (by simp [lengths])
    simp only [ofTuple_15] at a15
    have a18 := hA 18 (by simp [lengths])
    simp only [ofTuple_18] at a18
    have a30 := hA 30 (by simp [lengths])
    simp only [ofTuple_30] at a30
    have a45 := hA 45 (by simp [lengths])
    simp only [ofTuple_45] at a45
    have a90 := hA 90 (by simp [lengths])
    simp only [ofTuple_90] at a90
    have e3_6 := hB 3 (by simp [lengths]) 6 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_3, ofTuple_6] at e3_6
    have e3_9 := hB 3 (by simp [lengths]) 9 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_3, ofTuple_9] at e3_9
    have e3_15 := hB 3 (by simp [lengths]) 15 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_3, ofTuple_15] at e3_15
    have e5_10 := hB 5 (by simp [lengths]) 10 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_5, ofTuple_10] at e5_10
    have e5_15 := hB 5 (by simp [lengths]) 15 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_5, ofTuple_15] at e5_15
    have e6_18 := hB 6 (by simp [lengths]) 18 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_6, ofTuple_18] at e6_18
    have e6_30 := hB 6 (by simp [lengths]) 30 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_6, ofTuple_30] at e6_30
    have e9_18 := hB 9 (by simp [lengths]) 18 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_9, ofTuple_18] at e9_18
    have e9_45 := hB 9 (by simp [lengths]) 45 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_9, ofTuple_45] at e9_45
    have e10_30 := hB 10 (by simp [lengths]) 30 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_10, ofTuple_30] at e10_30
    have e15_30 := hB 15 (by simp [lengths]) 30 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_15, ofTuple_30] at e15_30
    have e15_45 := hB 15 (by simp [lengths]) 45 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_15, ofTuple_45] at e15_45
    have e18_90 := hB 18 (by simp [lengths]) 90 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_18, ofTuple_90] at e18_90
    have e30_90 := hB 30 (by simp [lengths]) 90 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_30, ofTuple_90] at e30_90
    have e45_90 := hB 45 (by simp [lengths]) 90 (by simp [lengths]) (by norm_num)
    simp only [ofTuple_45, ofTuple_90] at e45_90
    refine ⟨⟨a3, a5, a6, a9, a10, a15, a18, a30, a45, a90⟩, ⟨e3_6, e3_9, e3_15, e5_10, e5_15, e6_18, e6_30, e9_18, e9_45, e10_30, e15_30, e15_45, e18_90, e30_90, e45_90⟩, ?_, ?_, ?_⟩
    · simpa only [ofTuple_9, ofTuple_18, ofTuple_6] using h2
    · simpa only [ofTuple_18, ofTuple_45, ofTuple_90, ofTuple_30] using h3
    · simpa only [ofTuple_90, ofTuple_30, ofTuple_45] using h4
  · rintro ⟨⟨hA3, hA5, hA6, hA9, hA10, hA15, hA18, hA30, hA45, hA90⟩, ⟨e3_6, e3_9, e3_15, e5_10, e5_15, e6_18, e6_30, e9_18, e9_45, e10_30, e15_30, e15_45, e18_90, e30_90, e45_90⟩, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [ofTuple_3, ofTuple_5, ofTuple_6, ofTuple_9, ofTuple_10, ofTuple_15, ofTuple_18, ofTuple_30, ofTuple_45, ofTuple_90] <;> assumption
    · intro x hx y hy hxy
      simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [ofTuple_3, ofTuple_5, ofTuple_6, ofTuple_9, ofTuple_10, ofTuple_15, ofTuple_18, ofTuple_30, ofTuple_45, ofTuple_90]
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact e3_6
      · exact e3_9
      · exact absurd hxy (by norm_num)
      · exact e3_15
      · exact (e3_6).trans e6_18
      · exact (e3_6).trans e6_30
      · exact (e3_9).trans e9_45
      · exact ((e3_6).trans e6_18).trans e18_90
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact e5_10
      · exact e5_15
      · exact absurd hxy (by norm_num)
      · exact (e5_10).trans e10_30
      · exact (e5_15).trans e15_45
      · exact ((e5_10).trans e10_30).trans e30_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact e6_18
      · exact e6_30
      · exact absurd hxy (by norm_num)
      · exact (e6_18).trans e18_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact e9_18
      · exact absurd hxy (by norm_num)
      · exact e9_45
      · exact (e9_18).trans e18_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact e10_30
      · exact absurd hxy (by norm_num)
      · exact (e10_30).trans e30_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact e15_30
      · exact e15_45
      · exact (e15_30).trans e30_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact e18_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact absurd hxy (by norm_num)
      · exact e30_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
      · exact e45_90
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact absurd hxy (by norm_num)
      · exact dvd_rfl
    · simpa only [ofTuple_9, ofTuple_18, ofTuple_6] using h2
    · simpa only [ofTuple_18, ofTuple_45, ofTuple_90, ofTuple_30] using h3
    · simpa only [ofTuple_90, ofTuple_30, ofTuple_45] using h4

end DucciV
