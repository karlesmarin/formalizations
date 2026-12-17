/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVTower

/-!
# Ducci IV: the list of sizes of the two towers is attained (both inclusions)

`DucciIVTower.sizes_of_tower` shows that the size `2^{1-E_a} q^{a-Y_a}` of a profile satisfying the
combinatorial conditions of the theorem on towers, with the closures `X_a = 0`, `Y_{a-1} = 0`,
lies in the list `2^{1-ε} q^{a-j}` of the Wieferich corollary. Here we add the converse at the level
of those conditions: every element of the list is the size of a profile that satisfies them (with
`X = 0`, `Y_j = 0` and `E_j = 0` for `j < a`, so also `E_{a-1} = 0`). Hence the set of sizes of
admissible closed profiles equals `sizes q a w`, both inclusions, with no hypothesis on `q`.

Not formalized: that a profile satisfying the conditions is realised by a prime `p ∤ 2q` (the
sufficiency in the theorem on towers, which needs Chebotarev-type density) and that the closures
force `X_a = 0`, `Y_{a-1} = 0`, `E_{a-1} = 0`. The natural subtractions `1 - E a` and `a - Y a` are
harmless: `E a ≤ 1` and `Y a ≤ a` are part of the conditions.

## Main results

* `DucciIVTowerStatement.profile_of_mem_sizes`: every size in the list comes from a closed profile
* `DucciIVTowerStatement.sizes_eq`: the list equals the set of sizes of closed admissible profiles

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Theorem on towers and the Wieferich corollary.
-/

@[expose] public section

namespace DucciIVTowerStatement

open DucciIVTower

/-- Every element of the list of sizes is the size of an admissible closed profile. -/
theorem profile_of_mem_sizes {q a w : ℕ} (ha : 2 ≤ a) {s : ℕ} (hs : s ∈ sizes q a w) :
    ∃ X Y E : ℕ → ℕ, TowerCond a w X Y E ∧ X a = 0 ∧ Y (a - 1) = 0 ∧ E (a - 1) = 0 ∧
      s = 2 ^ (1 - E a) * q ^ (a - Y a) := by
  unfold sizes at hs
  rw [Finset.mem_image] at hs
  obtain ⟨⟨ε, k⟩, hmem, rfl⟩ := hs
  simp only [Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨hε, hk⟩ := hmem
  refine ⟨fun _ => 0, fun j => if j = a then k else 0, fun j => if j = a then ε else 0,
    ?_, by simp, ?_, ?_, ?_⟩
  · have hka : k ≤ a := by
      by_cases h : w < a
      · simp only [h, ↓reduceIte] at hk; omega
      · simp only [h, ↓reduceIte] at hk; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros; simp
    · intro j _ hj; split_ifs <;> omega
    · intro j _ hj; split_ifs <;> omega
    · intro j _ hj; split_ifs <;> omega
    · intro j _ hj; split_ifs <;> omega
    · intro j hwj hja hlt
      have hj : j = a := by
        by_contra hne; simp [hne] at hlt
      subst hj
      have h1 : j - 1 ≠ j := by omega
      simp only [↓reduceIte, h1]
      split_ifs at hlt <;> omega
    · intro j hwj hja hlt
      have hj : j = a := by
        by_contra hne; simp [hne] at hlt
      subst hj
      have : w < j := hwj
      simp only [this, ↓reduceIte] at hk
      simp only [↓reduceIte] at hlt
      omega
  · simp only [show a - 1 ≠ a by omega, ↓reduceIte]
  · simp only [show a - 1 ≠ a by omega, ↓reduceIte]
  · simp only [↓reduceIte]

/-- The list `sizes q a w` is exactly the set of sizes `2^{1-E_a} q^{a-Y_a}` of the admissible
profiles with the closures `X_a = 0`, `Y_{a-1} = 0`: both inclusions. -/
theorem sizes_eq {q a w : ℕ} (ha : 2 ≤ a) :
    {s | s ∈ sizes q a w} =
      {s | ∃ X Y E : ℕ → ℕ, TowerCond a w X Y E ∧ X a = 0 ∧ Y (a - 1) = 0 ∧
        s = 2 ^ (1 - E a) * q ^ (a - Y a)} := by
  ext s
  constructor
  · intro hs
    obtain ⟨X, Y, E, hc, hX, hY, -, h⟩ := profile_of_mem_sizes ha hs
    exact ⟨X, Y, E, hc, hX, hY, h⟩
  · rintro ⟨X, Y, E, hc, hX, hY, rfl⟩
    exact sizes_of_tower ha hc hX hY

end DucciIVTowerStatement
