/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciVHeight
public import Formalizations.Dynamics.Ducci.DucciVIFive

/-!
# Ducci VI. The power-of-five test at 30 and 90

For all primes p not dividing 90, this file proves the two index equalities
and the modular power test in the Ducci VI calculation. In particular it separates
the two possible ternary heights without passing to a field of degree four.
All three statements use the index of the actual Ducci shift group.
There are no statistical assumptions. Binary heights and the distribution
of profiles in residue classes are outside this result.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The results and their scope are stated above.
-/

@[expose] public section

namespace DucciVIHeight

noncomputable section

open DucciVHeight DucciIVIndex DucciVGood DucciVIFive

variable {p : ℕ} [Fact p.Prime]

def q (p : ℕ) [Fact p.Prime] := orderOf (5 : ZMod p)

theorem five_ne_zero (hp : p.Coprime 90) : (5 : ZMod p) ≠ 0 := by
  have he := (Fact.out : p.Prime).coprime_iff_not_dvd.mp (hp.coprime_dvd_right (by decide : 5 ∣ 90))
  have hz : (↑(5 : ℕ) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff 5 p).mp he
  simpa using hz

theorem q_dvd (hp : p.Coprime 90) : q p ∣ p-1 :=
  ZMod.orderOf_dvd_card_sub_one (five_ne_zero hp)

theorem q_pos (hp : p.Coprime 90) : 0 < q p :=
  Nat.pos_of_dvd_of_pos (q_dvd hp) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

theorem q_iff (p b : ℕ) [Fact p.Prime] :
    q p ∣ b ↔ (5 : AlgebraicClosure (ZMod p))^b = 1 := by
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  rw [q, orderOf_dvd_iff_pow_eq_one, ← f.injective.eq_iff]
  simp [map_ofNat]

private theorem val_dvd {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) :
    padicValNat 3 a ≤ padicValNat 3 b :=
  (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans hd)

private theorem val_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 3 (Nat.lcm a b) = max (padicValNat 3 a) (padicValNat 3 b) := by
  simp only [← Nat.factorization_def _ Nat.prime_three, Nat.factorization_lcm ha hb, Finsupp.sup_apply]

private theorem upper {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ∣ Nat.lcm a (Nat.lcm b c) * 2) :
    padicValNat 3 d ≤ max (padicValNat 3 a) (max (padicValNat 3 b) (padicValNat 3 c)) := by
  have hl := Nat.lcm_ne_zero ha (Nat.lcm_ne_zero hb hc)
  have he := val_dvd (mul_ne_zero hl (by decide : 2 ≠ 0)) hd
  rw [padicValNat.mul hl (by decide), val_lcm ha (Nat.lcm_ne_zero hb hc), val_lcm hb hc,
    show padicValNat 3 2 = 0 by decide +kernel] at he
  exact he

/-- Lower and upper divisibility witnesses, before taking any valuations. -/
theorem bounds (hp : p.Coprime 90) :
    q p ∣ s p 30 ∧ q p ∣ s p 90 ∧
    s p 30 ∣ Nat.lcm (s p 6) (Nat.lcm (s p 15) (q p)) * 2 ∧
    s p 90 ∣ Nat.lcm (s p 18) (Nat.lcm (s p 45) (q p)) * 2 := by
  obtain ⟨z, hz⟩ := root_exists (hp.coprime_dvd_right (by decide : 45 ∣ 90))
  have g6 := common hp (by decide : 6 ∣ 90)
  have g15 := common hp (by decide : 15 ∣ 90)
  have g18 := common hp (by decide : 18 ∣ 90)
  have g30 := common hp (by decide : 30 ∣ 90)
  have g45 := common hp (by decide : 45 ∣ 90)
  have g90 := common hp (by decide : 90 ∣ 90)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (q_iff p _).mpr (scalar hz ((g30 _).mp dvd_rfl))
  · exact (q_iff p _).mpr (scalar hz (((g90 _).mp dvd_rfl).down (by decide)))
  · exact (g30 _).mpr (thirty hz ((g6 _).mp (Nat.dvd_lcm_left _ _))
      ((g15 _).mp ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)))
      ((q_iff p _).mp ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))))
  · exact (g90 _).mpr (DucciVIFive.ninety hz ((g18 _).mp (Nat.dvd_lcm_left _ _))
      ((g45 _).mp ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)))
      ((q_iff p _).mp ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))))

/-- The extra contribution at 30 is visible only to height one. -/
theorem at_thirty (hp : p.Coprime 90) :
    padicValNat 3 (I p 30) = max (max (padicValNat 3 (I p 6)) (padicValNat 3 (I p 15)))
      (min 1 (padicValNat 3 (q p))) := by
  have ma := height_mono (p := p) Nat.prime_three (by decide : 6 ∣ 30)
  have mb := height_mono (p := p) Nat.prime_three (by decide : 15 ∣ 30)
  have mc := val_dvd (pos p 30).ne' (bounds hp).1
  have hu := upper (pos p 6).ne' (pos p 15).ne' (q_pos hp).ne' (bounds hp).2.2.1
  have h6 := valuation (by decide : 3 ≤ 6) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h15 := valuation (by decide : 3 ≤ 15) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h30 := valuation (by decide : 3 ≤ 30) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  rw [show padicValNat 3 6 = 1 by decide +kernel] at h6
  rw [show padicValNat 3 15 = 1 by decide +kernel] at h15
  rw [show padicValNat 3 30 = 1 by decide +kernel] at h30
  omega

/-- At length 90 the same contribution is visible up to height two. -/
theorem at_ninety (hp : p.Coprime 90) :
    padicValNat 3 (I p 90) = max (max (padicValNat 3 (I p 18)) (padicValNat 3 (I p 45)))
      (min 2 (padicValNat 3 (q p))) := by
  have ma := height_mono (p := p) Nat.prime_three (by decide : 18 ∣ 90)
  have mb := height_mono (p := p) Nat.prime_three (by decide : 45 ∣ 90)
  have mc := val_dvd (pos p 90).ne' (bounds hp).2.1
  have hu := upper (pos p 18).ne' (pos p 45).ne' (q_pos hp).ne' (bounds hp).2.2.2
  have h18 := valuation (by decide : 3 ≤ 18) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h45 := valuation (by decide : 3 ≤ 45) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h90 := valuation (by decide : 3 ≤ 90) hp Nat.prime_three (by decide)
  rw [show padicValNat 3 18 = 2 by decide +kernel] at h18
  rw [show padicValNat 3 45 = 2 by decide +kernel] at h45
  rw [show padicValNat 3 90 = 2 by decide +kernel] at h90
  omega

/-- Remove k−j factors of 3 from N to test whether a divisor has height at most j. -/
theorem remove {N a : ℕ} (hN : N ≠ 0) (ha : a ∣ N) (j : ℕ) :
    a ∣ N / 3 ^ (padicValNat 3 N - j) ↔ padicValNat 3 a ≤ j := by
  have h0 := ne_zero_of_dvd_ne_zero hN ha
  have hm := val_dvd hN ha
  have hd : 3 ^ (padicValNat 3 N - j) ∣ N :=
    (padicValNat_dvd_iff_le hN).mpr (Nat.sub_le _ _)
  rw [Nat.dvd_div_iff_mul_dvd hd, ← Nat.factorization_le_iff_dvd
    (mul_ne_zero (pow_ne_zero _ (by decide)) h0) hN,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) h0, Nat.prime_three.factorization_pow]
  constructor
  · intro h
    have hh := h 3
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorization_def a Nat.prime_three,
      Nat.factorization_def N Nat.prime_three] at hh
    omega
  · intro h r
    rw [Finsupp.add_apply]
    by_cases e : r = 3
    · subst r
      rw [Finsupp.single_eq_same, Nat.factorization_def a Nat.prime_three,
        Nat.factorization_def N Nat.prime_three]
      omega
    · rw [Finsupp.single_eq_of_ne e, zero_add]
      exact ((Nat.factorization_le_iff_dvd h0 hN).mpr ha) r

theorem threshold (hp : p.Coprime 90) (j : ℕ) :
    (5 : ZMod p)^((p-1) / 3^(padicValNat 3 (p-1) - j)) = 1 ↔ padicValNat 3 (q p) ≤ j := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact remove (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne' (q_dvd hp) j

def short (p : ℕ) : ℕ :=
  let v := padicValNat 3 (p-1)
  let z := (5 : ZMod p)^((p-1)/3^v)
  if v = 0 then 0 else if z = 1 then 0 else if z^3 = 1 then 1 else 2

/-- The two-power test for the truncated height, including the early exit. -/
theorem short_eq (hp : p.Coprime 90) : short p = min 2 (padicValNat 3 (q p)) := by
  have hm := val_dvd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne' (q_dvd hp)
  have ht := threshold hp 0
  rw [Nat.sub_zero] at ht
  by_cases h0 : padicValNat 3 (p-1) = 0
  · simp only [short, h0, ↓reduceIte]
    omega
  have hk : 1 ≤ padicValNat 3 (p - 1) := by omega
  have he : (p-1) / 3 ^ (padicValNat 3 (p-1) - 1) =
      (p-1) / 3 ^ padicValNat 3 (p-1) * 3 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 ^ (padicValNat 3 (p-1)-1) by positivity)
    rw [Nat.div_mul_cancel ((padicValNat_dvd_iff_le
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne').mpr (Nat.sub_le _ _)), mul_assoc,
      ← pow_succ', Nat.sub_add_cancel hk, Nat.div_mul_cancel pow_padicValNat_dvd]
  have ht1 := threshold hp 1
  rw [he, pow_mul] at ht1
  simp only [short, h0, ↓reduceIte, ht, ht1]
  split_ifs <;> omega

/-- The extra ternary factor is decided by one power whenever the two proper
heights are at most one. The assumption u₃₀ = 1 is not needed for this test. -/
theorem extra (hp : p.Coprime 90)
    (h18 : padicValNat 3 (I p 18) < 2) (h45 : padicValNat 3 (I p 45) < 2) :
    padicValNat 3 (I p 90) = 2 ↔
      (5 : ZMod p)^((p-1) / 3^(padicValNat 3 (p-1) - 1)) ≠ 1 := by
  rw [at_ninety hp, Ne, threshold hp]
  omega

theorem iff_nine (hp : p.Coprime 90)
    (h18 : padicValNat 3 (I p 18) < 2) (h45 : padicValNat 3 (I p 45) < 2) :
    9 ∣ I p 90 ↔ 9 ∣ q p := by
  have hn := ne_zero_of_dvd_ne_zero (show 90 ≠ 0 by decide) (I_dvd p 90)
  rw [show 9 = 3^2 by rfl, padicValNat_dvd_iff_le hn, padicValNat_dvd_iff_le (q_pos hp).ne',
    at_ninety hp]
  omega

end

end DucciVIHeight
