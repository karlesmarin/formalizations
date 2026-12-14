/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciVProfile
public import Mathlib.NumberTheory.Divisors

/-!
# Ducci V: the possible endings of a profile

Fix the nine proper indices of a profile and put `m = lcm (I₁₈, I₃₀, I₄₅)`. The values of `I₉₀` that
complete the four conditions of the classification at 90 are exactly `m · 2^δ · 3^ε` with
`δ, ε ∈ {0, 1}`; `δ = 1` is allowed exactly when `m` is odd and `ε = 1` exactly when `3 ∣ I₃₀` and
`9 ∤ m`, independently. Here a list is a profile when it satisfies the four conditions
`DucciV.Cond`; that this is equivalent to being realised by a prime is not formalized here.

## Main results

* `DucciV.ultimo`: the admissible `I₉₀` are the numbers `m · 2^δ · 3^ε` with the stated freedom
* `DucciV.ultimo_two`: `δ = 1` is attainable exactly when `m` is odd
* `DucciV.ultimo_three`: `ε = 1` is attainable exactly when `3 ∣ I₃₀` and `9 ∤ m`

## References

* C. Marín, *Ducci's last shift. What the divisors of 90 reveal*, preprint (2026), no DOI yet; Corollary `cor:ultimo`.
-/

@[expose] public section

namespace DucciV

/-- The part of the conditions that involves the last index `j = I₉₀`, for `g = I₁₈`, `h = I₃₀`,
`i = I₄₅`. -/
def Tail (g h i j : ℕ) : Prop :=
  g ∣ j ∧ h ∣ j ∧ i ∣ j ∧ j ∣ 90 ∧
    (max (padicValNat 3 g) (padicValNat 3 i) < padicValNat 3 j → padicValNat 3 h = 1) ∧
    padicValNat 5 j = max (padicValNat 5 h) (padicValNat 5 i)

instance (g h i j : ℕ) : Decidable (Tail g h i j) := by unfold Tail; infer_instance

/-- The set of endings `m · 2^δ · 3^ε` of Corollary `cor:ultimo`, with `m = lcm (g, h, i)`. -/
def Ending (g h i j : ℕ) : Prop :=
  ∃ δ ε : ℕ, δ ≤ 1 ∧ ε ≤ 1 ∧ (δ = 1 → Odd (Nat.lcm g (Nat.lcm h i))) ∧
    (ε = 1 → 3 ∣ h ∧ ¬ 9 ∣ Nat.lcm g (Nat.lcm h i)) ∧
    j = Nat.lcm g (Nat.lcm h i) * 2 ^ δ * 3 ^ ε

private theorem tail_iff_fin :
    ∀ g ∈ Nat.divisors 18, ∀ h ∈ Nat.divisors 30, ∀ i ∈ Nat.divisors 45, ∀ j ∈ Nat.divisors 90,
      (Tail g h i j ↔
        ∃ δ ∈ Finset.range 2, ∃ ε ∈ Finset.range 2, (δ = 1 → Odd (Nat.lcm g (Nat.lcm h i))) ∧
          (ε = 1 → 3 ∣ h ∧ ¬ 9 ∣ Nat.lcm g (Nat.lcm h i)) ∧
          j = Nat.lcm g (Nat.lcm h i) * 2 ^ δ * 3 ^ ε) := by
  decide +kernel

/-- Over the divisors of `18`, `30`, `45` and `90` the last-index conditions are exactly the
endings of Corollary `cor:ultimo`. -/
theorem tail_iff {g h i j : ℕ} (hg : g ∣ 18) (hh : h ∣ 30) (hi : i ∣ 45) (hj : j ∣ 90) :
    Tail g h i j ↔ Ending g h i j := by
  have := tail_iff_fin g (Nat.mem_divisors.2 ⟨hg, by norm_num⟩) h
    (Nat.mem_divisors.2 ⟨hh, by norm_num⟩) i (Nat.mem_divisors.2 ⟨hi, by norm_num⟩) j
    (Nat.mem_divisors.2 ⟨hj, by norm_num⟩)
  rw [this]
  constructor
  · rintro ⟨δ, hδ, ε, hε, h1, h2, h3⟩
    exact ⟨δ, ε, by simpa [Nat.lt_succ_iff] using hδ, by simpa [Nat.lt_succ_iff] using hε,
      h1, h2, h3⟩
  · rintro ⟨δ, ε, hδ, hε, h1, h2, h3⟩
    exact ⟨δ, by simpa [Nat.lt_succ_iff] using hδ, ε, by simpa [Nat.lt_succ_iff] using hε,
      h1, h2, h3⟩

private theorem ending_dvd_fin :
    ∀ g ∈ Nat.divisors 18, ∀ h ∈ Nat.divisors 30, ∀ i ∈ Nat.divisors 45,
      ∀ δ ∈ Finset.range 2, ∀ ε ∈ Finset.range 2, (δ = 1 → Odd (Nat.lcm g (Nat.lcm h i))) →
        (ε = 1 → 3 ∣ h ∧ ¬ 9 ∣ Nat.lcm g (Nat.lcm h i)) →
        Nat.lcm g (Nat.lcm h i) * 2 ^ δ * 3 ^ ε ∣ 90 := by
  decide +kernel

/-- Corollary `cor:ultimo`. For the nine proper indices of a realisable profile, with
`m = lcm (I₁₈, I₃₀, I₄₅)`, the list is completed by `I₉₀ = j` satisfying the four conditions iff
`j = m · 2^δ · 3^ε` with `δ, ε ∈ {0, 1}`, `δ = 1 → m` odd and `ε = 1 → 3 ∣ I₃₀ ∧ 9 ∤ m`. -/
theorem ultimo (a b c d e f g h i : ℕ)
    (hreal : ∃ j₀, Cond (ofTuple a b c d e f g h i j₀)) (j : ℕ) :
    Cond (ofTuple a b c d e f g h i j) ↔
      ∃ δ ε : ℕ, δ ≤ 1 ∧ ε ≤ 1 ∧ (δ = 1 → Odd (Nat.lcm g (Nat.lcm h i))) ∧
        (ε = 1 → 3 ∣ h ∧ ¬ 9 ∣ Nat.lcm g (Nat.lcm h i)) ∧
        j = Nat.lcm g (Nat.lcm h i) * 2 ^ δ * 3 ^ ε := by
  obtain ⟨j₀, hj₀⟩ := hreal
  obtain ⟨⟨ha, hb, hc, hd, he, hf, hg, hh, hi, -⟩, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10,
    k11, k12, -, -, -⟩, hc2, -, -⟩ := (cond_iff _ _ _ _ _ _ _ _ _ _).1 hj₀
  rw [cond_iff]
  constructor
  · rintro ⟨⟨-, -, -, -, -, -, -, -, -, hj⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, l1, l2, l3⟩,
      -, l4, l5⟩
    exact (tail_iff hg hh hi hj).1 ⟨l1, l2, l3, hj, l4, l5⟩
  · intro hend
    have hj : j ∣ 90 := by
      obtain ⟨δ, ε, hδ, hε, h1, h2, rfl⟩ := hend
      exact ending_dvd_fin g (Nat.mem_divisors.2 ⟨hg, by norm_num⟩) h
        (Nat.mem_divisors.2 ⟨hh, by norm_num⟩) i (Nat.mem_divisors.2 ⟨hi, by norm_num⟩) δ
        (Finset.mem_range.2 (by omega)) ε (Finset.mem_range.2 (by omega)) h1 h2
    obtain ⟨l1, l2, l3, -, l4, l5⟩ := (tail_iff hg hh hi hj).2 hend
    exact ⟨⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj⟩,
      ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, l1, l2, l3⟩, hc2, l4, l5⟩

private theorem lcm_pos' {g h i : ℕ} (hg : g ∣ 18) (hh : h ∣ 30) (hi : i ∣ 45) :
    0 < Nat.lcm g (Nat.lcm h i) :=
  Nat.lcm_pos (Nat.pos_of_dvd_of_pos hg (by norm_num))
    (Nat.lcm_pos (Nat.pos_of_dvd_of_pos hh (by norm_num)) (Nat.pos_of_dvd_of_pos hi (by norm_num)))

/-- Corollary `cor:ultimo`, second sentence: an ending with the factor `2` (`δ = 1`) occurs exactly
when `m = lcm (I₁₈, I₃₀, I₄₅)` is odd. -/
theorem ultimo_two (a b c d e f g h i : ℕ)
    (hreal : ∃ j₀, Cond (ofTuple a b c d e f g h i j₀)) :
    (∃ j, Cond (ofTuple a b c d e f g h i j) ∧
        ∃ ε : ℕ, ε ≤ 1 ∧ j = Nat.lcm g (Nat.lcm h i) * 2 * 3 ^ ε) ↔
      Odd (Nat.lcm g (Nat.lcm h i)) := by
  obtain ⟨j₀, hj₀⟩ := hreal
  obtain ⟨⟨-, -, -, -, -, -, hg, hh, hi, -⟩, -⟩ := (cond_iff _ _ _ _ _ _ _ _ _ _).1 hj₀
  have hm := lcm_pos' hg hh hi
  constructor
  · rintro ⟨j, hj, ε, hε, rfl⟩
    obtain ⟨δ, ε', hδ, hε', h1, -, h3⟩ := (ultimo a b c d e f g h i ⟨j₀, hj₀⟩ _).1 hj
    have h4 : 2 * 3 ^ ε = 2 ^ δ * 3 ^ ε' := by
      apply Nat.eq_of_mul_eq_mul_left hm
      calc _ = Nat.lcm g (Nat.lcm h i) * 2 * 3 ^ ε := by ring
        _ = _ := by rw [h3]; ring
    have hδ1 : δ = 1 := by
      interval_cases δ <;> interval_cases ε <;> interval_cases ε' <;> simp_all
    exact h1 hδ1
  · intro hodd
    refine ⟨_, (ultimo a b c d e f g h i ⟨j₀, hj₀⟩ _).2 ⟨1, 0, le_rfl, by norm_num,
      fun _ => hodd, by simp, rfl⟩, 0, by norm_num, by ring⟩

/-- Corollary `cor:ultimo`, second sentence: an ending with the factor `3` (`ε = 1`) occurs exactly
when `3 ∣ I₃₀` and `9 ∤ m`. -/
theorem ultimo_three (a b c d e f g h i : ℕ)
    (hreal : ∃ j₀, Cond (ofTuple a b c d e f g h i j₀)) :
    (∃ j, Cond (ofTuple a b c d e f g h i j) ∧
        ∃ δ : ℕ, δ ≤ 1 ∧ j = Nat.lcm g (Nat.lcm h i) * 2 ^ δ * 3) ↔
      (3 ∣ h ∧ ¬ 9 ∣ Nat.lcm g (Nat.lcm h i)) := by
  obtain ⟨j₀, hj₀⟩ := hreal
  obtain ⟨⟨-, -, -, -, -, -, hg, hh, hi, -⟩, -⟩ := (cond_iff _ _ _ _ _ _ _ _ _ _).1 hj₀
  have hm := lcm_pos' hg hh hi
  constructor
  · rintro ⟨j, hj, δ, hδ, rfl⟩
    obtain ⟨δ', ε', hδ', hε', -, h2, h3⟩ := (ultimo a b c d e f g h i ⟨j₀, hj₀⟩ _).1 hj
    have h4 : 2 ^ δ * 3 = 2 ^ δ' * 3 ^ ε' := by
      apply Nat.eq_of_mul_eq_mul_left hm
      calc _ = Nat.lcm g (Nat.lcm h i) * 2 ^ δ * 3 := by ring
        _ = _ := by rw [h3]; ring
    have hε1 : ε' = 1 := by
      interval_cases δ <;> interval_cases δ' <;> interval_cases ε' <;> simp_all
    exact h2 hε1
  · intro h3
    refine ⟨_, (ultimo a b c d e f g h i ⟨j₀, hj₀⟩ _).2 ⟨0, 1, by norm_num, le_rfl,
      by simp, fun _ => h3, rfl⟩, 0, by norm_num, by ring⟩

end DucciV
