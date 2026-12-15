/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVIndex

/-!
# Ducci IV: necessity of the divisibility of indices, and the count of the profiles of 45

If `d ∣ c` are two lengths of a family, the indices satisfy `I_d ∣ I_c` (restriction to a divisor):
this is the necessity half of the theorem on odd profiles. For the divisors `3, 5, 9, 15, 45` of
`45` there are `2·2·3·4·6 = 288` candidate lists of indices, each `I_d ∣ d`; exactly `56` satisfy
the divisibility condition, which is the same as the three displayed relations, and the four panels
of the figure, according to `(I₃, I₅)`, hold `33`, `9`, `11` and `3` of them. Not formalized here:
sufficiency (realisation of every compatible profile by primes), the rational and computable natural
density, and its positivity among the primes `p ≡ 1 mod N`.

## Main results

* `DucciIVOdd.necessity`: `d ∣ c` in the family implies `I_d ∣ I_c`
* `DucciIVOdd.compat_iff`: the divisibility condition on `{3, 5, 9, 15, 45}` is the pairwise relation `Adm`
* `DucciIVOdd.adm_iff`: `Adm` is the three relations displayed in the paper
* `DucciIVOdd.card_cand`: `288` candidates
* `DucciIVOdd.card_adm`: `56` admissible profiles
* `DucciIVOdd.panel_11`: the panel `(I₃, I₅) = (1, 1)` holds `33`
* `DucciIVOdd.panel_31`: the panel `(3, 1)` holds `9`
* `DucciIVOdd.panel_15`: the panel `(1, 5)` holds `11`
* `DucciIVOdd.panel_35`: the panel `(3, 5)` holds `3`

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Theorem the theorem on odd profiles (necessity, and the count of the profiles of 45).
-/

@[expose] public section

namespace DucciIVOdd

/-- The index `I_d(p)` of `DucciIVIndex`, extended by `0` to `d = 0`. -/
noncomputable def Iv (p d : ℕ) [NeZero p] : ℕ :=
  if h : 0 < d then (haveI := NeZero.of_pos h; DucciIVIndex.I p d) else 0

/-- Necessity in `thm:odd`: if the profile `I_d(p) = i_d` is realised, then `d ∣ c` in the family
implies `i_d ∣ i_c`. Only the lengths in the family need be positive; no hypothesis on `p` is
needed (the paper takes `p` prime and the lengths odd). -/
theorem necessity (p : ℕ) [NeZero p] (D : Finset ℕ) (hpos : ∀ d ∈ D, 0 < d) (i : ℕ → ℕ)
    (hi : ∀ d ∈ D, Iv p d = i d) :
    ∀ d ∈ D, ∀ c ∈ D, d ∣ c → i d ∣ i c := by
  intro d hd c hc hdc
  have hd0 := hpos d hd
  have hc0 := hpos c hc
  have : NeZero d := NeZero.of_pos hd0
  have : NeZero c := NeZero.of_pos hc0
  rw [← hi d hd, ← hi c hc]
  simp only [Iv, hd0, hc0, ↓reduceDIte]
  exact DucciIVIndex.I_dvd_of_dvd p c hdc

/-- A candidate list `(I₃, I₅, I₉, I₁₅, I₄₅)`, each index dividing its length. -/
def cand : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Nat.divisors 3 ×ˢ Nat.divisors 5 ×ˢ Nat.divisors 9 ×ˢ Nat.divisors 15 ×ˢ Nat.divisors 45

/-- The divisibility condition of `thm:odd` on the lengths `3, 5, 9, 15, 45`: `d ∣ c` implies
`i_d ∣ i_c`, written for every pair of distinct lengths with `d ∣ c`. -/
def Adm (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  x.1 ∣ x.2.2.1 ∧ x.1 ∣ x.2.2.2.1 ∧ x.1 ∣ x.2.2.2.2 ∧ x.2.1 ∣ x.2.2.2.1 ∧
    x.2.1 ∣ x.2.2.2.2 ∧ x.2.2.1 ∣ x.2.2.2.2 ∧ x.2.2.2.1 ∣ x.2.2.2.2

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Adm x) := by unfold Adm; infer_instance

/-- The admissibility in the family `{3, 5, 9, 15, 45}` is the pairwise condition `Adm`. -/
theorem compat_iff (i : ℕ → ℕ) :
    (∀ d ∈ ({3, 5, 9, 15, 45} : Finset ℕ), ∀ c ∈ ({3, 5, 9, 15, 45} : Finset ℕ), d ∣ c →
      i d ∣ i c) ↔ Adm (i 3, i 5, i 9, i 15, i 45) := by
  constructor
  · intro h
    refine ⟨h 3 (by simp) 9 (by simp) (by norm_num), h 3 (by simp) 15 (by simp) (by norm_num),
      h 3 (by simp) 45 (by simp) (by norm_num), h 5 (by simp) 15 (by simp) (by norm_num),
      h 5 (by simp) 45 (by simp) (by norm_num), h 9 (by simp) 45 (by simp) (by norm_num),
      h 15 (by simp) 45 (by simp) (by norm_num)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ d hd c hc hdc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd hc
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      first | exact dvd_rfl | assumption | (exfalso; revert hdc; norm_num)

theorem card_cand : cand.card = 288 := by decide +kernel

/-- The condition as the three relations displayed in the paper. -/
theorem adm_iff (a b d f i : ℕ) :
    Adm (a, b, d, f, i) ↔ a ∣ d ∧ Nat.lcm a b ∣ f ∧ Nat.lcm d f ∣ i := by
  simp only [Adm, Nat.lcm_dvd_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, ⟨h2, h4⟩, h6, h7⟩
  · rintro ⟨h1, ⟨h2, h4⟩, h6, h7⟩
    exact ⟨h1, h2, h1.trans h6, h4, h4.trans h7, h6, h7⟩

theorem card_adm : (cand.filter Adm).card = 56 := by decide +kernel

/-- The panel of the candidates with prescribed `(I₃, I₅)`. -/
def panel (a b : ℕ) : ℕ := ((cand.filter Adm).filter (fun x => x.1 = a ∧ x.2.1 = b)).card

theorem panel_11 : panel 1 1 = 33 := by decide +kernel
theorem panel_31 : panel 3 1 = 9 := by decide +kernel
theorem panel_15 : panel 1 5 = 11 := by decide +kernel
theorem panel_35 : panel 3 5 = 3 := by decide +kernel

end DucciIVOdd
