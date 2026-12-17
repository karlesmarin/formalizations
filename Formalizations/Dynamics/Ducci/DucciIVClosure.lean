/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVOdd
public import Formalizations.Dynamics.Ducci.DucciIVTower

/-!
# Ducci IV: closure at all proper divisors of `2 q^a` is closure at `q^a` and `2 q^(a-1)`

For an odd prime `q`, `a ≥ 2` and any `p`, requiring `I_b(p) = 1` at every proper divisor `b ≥ 3` of
`2 q^a` is equivalent to `I_{q^a}(p) = 1` and `I_{2 q^(a-1)}(p) = 1` (the divisor relation
`I_b ∣ I_n` of `DucciIVIndex.I_dvd_of_dvd` does the work). With `X_j = v_q(I_{q^j})`,
`Y_j = v_q(I_{2q^j})`, `E_j = v_2(I_{2q^j})` these closures force `X_a = 0`, `Y_{a-1} = 0`,
`E_{a-1} = 0`, and, with the conditions of the theorem on towers taken as hypotheses, the size
`2^{1-E_a} q^{a-Y_a}` lies in the list of `DucciIVTower.sizes`.
Not formalized here: the necessity of the conditions of the theorem on towers for the vectors
`X`, `Y`, `E` defined by the indices (they remain a hypothesis `TowerCond`), and the realisation
of each size by a prime.

## Main results

* `DucciIVClosure.closure_iff`: closure at all proper divisors `≥ 3` of `2 q^a` iff `F_{q^a} ∩ F_{2q^{a-1}}`
* `DucciIVClosure.closure_forces`: the closures give `X_a = 0`, `Y_{a-1} = 0`, `E_{a-1} = 0`
* `DucciIVClosure.size_mem_sizes`: under the closures and `TowerCond`, the size is in the list

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; corollary the Wieferich corollary (the equivalence of the closures and the values forced).
-/

@[expose] public section

namespace DucciIVClosure

open DucciIVOdd

/-- `X_j = v_q(I_{q^j})`. -/
noncomputable def X (p q : ℕ) [NeZero p] (j : ℕ) : ℕ := padicValNat q (Iv p (q ^ j))

/-- `Y_j = v_q(I_{2q^j})`. -/
noncomputable def Y (p q : ℕ) [NeZero p] (j : ℕ) : ℕ := padicValNat q (Iv p (2 * q ^ j))

/-- `E_j = v_2(I_{2q^j})`. -/
noncomputable def E (p q : ℕ) [NeZero p] (j : ℕ) : ℕ := padicValNat 2 (Iv p (2 * q ^ j))

/-- Restriction to a divisor, for the extended index `Iv`. -/
theorem Iv_dvd (p : ℕ) [NeZero p] {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (h : b ∣ c) :
    Iv p b ∣ Iv p c := by
  have : NeZero b := NeZero.of_pos hb
  have : NeZero c := NeZero.of_pos hc
  simp only [Iv, hb, hc, ↓reduceDIte]
  exact DucciIVIndex.I_dvd_of_dvd p c h

/-- A divisor of `2 q^a` that is not `2 q^a` divides `q^a` or `2 q^(a-1)`. -/
theorem dvd_cases {q a b : ℕ} (hq : q.Prime) (hb : b ∣ 2 * q ^ a)
    (hne : b ≠ 2 * q ^ a) : b ∣ q ^ a ∨ b ∣ 2 * q ^ (a - 1) := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hb
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp h2
  have h1' : b1 = 1 ∨ b1 = 2 := by
    have := (Nat.dvd_prime Nat.prime_two).mp h1
    exact this
  rcases h1' with rfl | rfl
  · left; simpa using Nat.pow_dvd_pow q hj
  · right
    have hjlt : j < a := by
      rcases Nat.lt_or_ge j a with h | h
      · exact h
      · exact absurd (by rw [show j = a by omega]) hne
    exact mul_dvd_mul_left 2 (Nat.pow_dvd_pow q (by omega))

/-- Closure at all proper divisors `≥ 3` of `2 q^a` is closure at `q^a` and at `2 q^(a-1)`. -/
theorem closure_iff (p : ℕ) [NeZero p] {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 2 ≤ a) :
    (∀ b, b ∣ 2 * q ^ a → 3 ≤ b → b < 2 * q ^ a → Iv p b = 1) ↔
      (Iv p (q ^ a) = 1 ∧ Iv p (2 * q ^ (a - 1)) = 1) := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqpos : 0 < q := hq.pos
  have hqa : 0 < q ^ a := pow_pos hqpos a
  have hqa1 : q ≤ q ^ (a - 1) := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (a - 1) := Nat.pow_le_pow_right hqpos (by omega)
  have hqa2 : q ^ a = q * q ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · intro h
    refine ⟨h _ ?_ ?_ ?_, h _ ?_ ?_ ?_⟩
    · exact Dvd.intro_left 2 rfl
    · nlinarith
    · omega
    · rw [hqa2]; exact ⟨q, by ring⟩
    · nlinarith
    · rw [hqa2]; nlinarith
  · rintro ⟨h1, h2⟩ b hb h3 hlt
    have hbpos : 0 < b := by omega
    rcases dvd_cases hq hb (by omega) with hd | hd
    · have := Iv_dvd p hbpos hqa hd
      rw [h1] at this
      exact Nat.dvd_one.mp this
    · have hpos : 0 < 2 * q ^ (a - 1) := by positivity
      have := Iv_dvd p hbpos hpos hd
      rw [h2] at this
      exact Nat.dvd_one.mp this

/-- The closures force `X_a = 0`, `Y_{a-1} = 0` and `E_{a-1} = 0`. -/
theorem closure_forces (p : ℕ) [NeZero p] {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 2 ≤ a)
    (h : ∀ b, b ∣ 2 * q ^ a → 3 ≤ b → b < 2 * q ^ a → Iv p b = 1) :
    X p q a = 0 ∧ Y p q (a - 1) = 0 ∧ E p q (a - 1) = 0 := by
  obtain ⟨h1, h2⟩ := (closure_iff p hq hq2 ha).mp h
  simp [X, Y, E, h1, h2]

/-- Under the closures and the conditions of the theorem on towers (a hypothesis), the size
`2^{1-E_a} q^{a-Y_a}` lies in the list of `cor:wieferich`. -/
theorem size_mem_sizes (p : ℕ) [NeZero p] {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 2 ≤ a)
    (hc : DucciIVTower.TowerCond a (DucciIVTower.w q) (X p q) (Y p q) (E p q))
    (h : ∀ b, b ∣ 2 * q ^ a → 3 ≤ b → b < 2 * q ^ a → Iv p b = 1) :
    2 ^ (1 - E p q a) * q ^ (a - Y p q a) ∈ DucciIVTower.sizes q a (DucciIVTower.w q) := by
  obtain ⟨hX, hY, -⟩ := closure_forces p hq hq2 ha h
  exact DucciIVTower.sizes_of_tower ha hc hX hY

end DucciIVClosure
