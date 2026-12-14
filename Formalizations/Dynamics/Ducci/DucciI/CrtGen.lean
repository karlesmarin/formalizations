/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Ducci I: Chinese remainder theorem for non-coprime moduli

The Chinese remainder theorem for a finite family of congruences whose moduli need not be coprime:
pairwise compatibility modulo the gcd suffices.

## Main results

* `DucciI.gen_crt`: pairwise compatible congruences `x ≡ a_i (mod P_i)` have a solution
* `DucciI.gcd_lcm_distrib`: distributivity of `gcd` over `lcm`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

namespace DucciI

theorem modEq_lcm_iff {a b m n : ℕ} :
    a ≡ b [MOD Nat.lcm m n] ↔ a ≡ b [MOD m] ∧ a ≡ b [MOD n] := by
  simp only [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

theorem gcd_lcm_distrib {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have hab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hac : Nat.gcd a c ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc)).ne'
  have hbc : Nat.gcd b c ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc)).ne'
  apply Nat.eq_of_factorization_eq
  · exact (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc)).ne'
  · exact Nat.lcm_ne_zero hac hbc
  · intro p
    rw [Nat.factorization_gcd hab hc, Nat.factorization_lcm ha hb,
      Nat.factorization_lcm hac hbc, Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
    simp only [Finsupp.inf_apply, Finsupp.sup_apply]
    omega

/-- Generalized CRT: congruences `x ≡ a_i (mod P_i)` that are pairwise compatible modulo `gcd (P_i, P_j)` have a solution. -/
theorem gen_crt {κ : Type*} [DecidableEq κ] (s : Finset κ) (P a : κ → ℕ)
    (hP : ∀ i ∈ s, 0 < P i)
    (hcomp : ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (P i) (P j)]) :
    ∃ x : ℕ, ∀ i ∈ s, x ≡ a i [MOD P i] := by
  have key : ∀ (s : Finset κ), (∀ i ∈ s, 0 < P i) →
      (∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (P i) (P j)]) →
      ∀ (c Q : ℕ), 0 < Q → (∀ i ∈ s, c ≡ a i [MOD Nat.gcd Q (P i)]) →
      ∃ x : ℕ, x ≡ c [MOD Q] ∧ ∀ i ∈ s, x ≡ a i [MOD P i] := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ c Q _ _; exact ⟨c, Nat.ModEq.refl _, by simp⟩
    | insert j s hj ih =>
      intro hPs hcs c Q hQ hc
      have hPj : 0 < P j := hPs j (Finset.mem_insert_self _ _)
      obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder' (hc j (Finset.mem_insert_self _ _))
      have hlcm : 0 < Nat.lcm Q (P j) := Nat.lcm_pos hQ hPj
      obtain ⟨x, hx1, hx2⟩ := ih (fun i hi => hPs i (Finset.mem_insert_of_mem hi))
        (fun i hi k hk => hcs i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk))
        z (Nat.lcm Q (P j)) hlcm (by
          intro i hi
          have hPi : P i ≠ 0 := (hPs i (Finset.mem_insert_of_mem hi)).ne'
          rw [gcd_lcm_distrib hQ.ne' hPj.ne' hPi, modEq_lcm_iff]
          constructor
          · exact (Nat.ModEq.of_dvd (Nat.gcd_dvd_left Q (P i)) hz1).trans
              (hc i (Finset.mem_insert_of_mem hi))
          · have h1 := Nat.ModEq.of_dvd (Nat.gcd_dvd_left (P j) (P i)) hz2
            have h2 := hcs j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
            exact h1.trans h2)
      rw [modEq_lcm_iff] at hx1
      refine ⟨x, hx1.1.trans hz1, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hx1.2.trans hz2
      · exact hx2 i hi'
  obtain ⟨x, -, hx⟩ := key s hP hcomp 0 1 Nat.one_pos (fun i _ => by simp [Nat.modEq_one])
  exact ⟨x, hx⟩

end DucciI
