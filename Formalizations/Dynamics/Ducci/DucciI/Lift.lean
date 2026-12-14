/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Lift3
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Ducci I: first return from modulus p to p^2 and Breuer's exceptional pairs

For a prime `p ∤ 2n`, the first return to the shift subgroup from modulus `p` to modulus `p^2` gains
a factor `p` exactly when `(p, n)` is nonexceptional in Breuer's sense. In length 4 the exceptional
primes are precisely the odd primes `p` with `2^(p-1) ≡ 1 (mod p^2)`, the Wieferich primes to base
2.

## Main results

* `DucciI.BreuerExceptional`: Breuer's exceptional pairs `(p, n)`
* `DucciI.prop_lift`: for `p ∤ 2n`: `a₂ = p a₁` iff `(p, n)` is nonexceptional
* `DucciI.prop_lift_four`: for `p` odd: `(p, 4)` is exceptional iff `2^(p-1) ≡ 1 (mod p^2)`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

/-- Breuer's exceptional pairs [Bre10, Def. 9.1]: `P_l ≠ p^(l-1) P₁` at some level `l ≥ 2`,
where `P_l` is the order of `D` on `K(ℤ_{p^l}^n)`. -/
def BreuerExceptional (p n : ℕ) [NeZero p] : Prop :=
  ∃ l, 2 ≤ l ∧ maxPer (p ^ l) n ≠ p ^ (l - 1) * maxPer p n

theorem not_exceptional_iff {p n : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ BreuerExceptional p n ↔ maxPer (p ^ 2) n = p * maxPer p n := by
  constructor
  · intro h
    by_contra h'
    exact h ⟨2, le_rfl, by rwa [show 2 - 1 = 1 from rfl, pow_one]⟩
  · rintro h ⟨l, hl, hne⟩
    exact hne (breuer_growth hp hp2 h l (by omega))

/-- `prop:lift` (first sentence). For `p ∤ 2n` prime, the first return to the shift subgroup
gains a factor `p` from modulus `p` to modulus `p²` exactly when `(p, n)` is nonexceptional in
Breuer's sense. -/
theorem prop_lift {p n : ℕ} [NeZero p] (hp : p.Prime) (hpn : ¬ p ∣ 2 * n) {a₁ a₂ : ℕ}
    (ha₁ : IsLeast (retSet p n) a₁) (ha₂ : IsLeast (retSet (p ^ 2) n) a₂) :
    a₂ = p * a₁ ↔ ¬ BreuerExceptional p n := by
  have hp2 : p ≠ 2 := by rintro rfl; exact hpn (dvd_mul_right 2 n)
  rw [(lift_levels hp hpn ha₁ ha₂).2, not_exceptional_iff hp hp2]

/-- The first returns exist at every level. -/
theorem first_returns_exist (p n : ℕ) [NeZero p] :
    (∃ a₁, IsLeast (retSet p n) a₁) ∧ ∃ a₂, IsLeast (retSet (p ^ 2) n) a₂ :=
  ⟨exists_first p n, exists_first (p ^ 2) n⟩

section Four

/-- `(a + c)^(j+1) = a^(j+1) + (j+1) a^j c` when `c² = 0`. -/
theorem add_pow_sq_zero {R : Type*} [CommRing R] (a c : R) (hc : c * c = 0) (j : ℕ) :
    (a + c) ^ (j + 1) = a ^ (j + 1) + ((j : R) + 1) * a ^ j * c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (((j : R) + 1) * a ^ j) * hc

theorem pm_pow {R : Type*} [CommRing R] {ε : R} (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    ε ^ k = 1 ∨ ε ^ k = -1 := by
  rcases hε with rfl | rfl
  · left; exact one_pow k
  · exact neg_one_pow_eq_or R k

/-- Arithmetic core in length four: with `E₁` the least positive `e` with `2^e ≡ ±1 (mod p)`,
`2^(E₁) ≡ ±1 (mod p²)` iff `p` is a Wieferich prime. -/
theorem E_mem_sq_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {E : ℕ}
    (hE : IsLeast (pmSet p) E) :
    E ∈ pmSet (p ^ 2) ↔ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : 1 < p := hp.one_lt
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hne := neg_one_ne_one hodd hp1
  have := Fact.mk hp
  have hferm : (2 : ZMod p) ^ (p - 1) = 1 := by
    apply ZMod.pow_card_sub_one_eq_one
    have := two_pow_ne_zero hodd hp1 1
    simpa using this
  obtain ⟨j, hjpos, hj⟩ := pm_mul hodd hp1 hE ⟨by omega, Or.inl hferm⟩
  have hW : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] ↔ (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rfl
  rw [hW]
  let φ := ZMod.castHom hdvd (ZMod p)
  have hφ2 : φ 2 = 2 := map_ofNat φ 2
  constructor
  · rintro ⟨-, hE2⟩
    have hpow : (2 : ZMod (p ^ 2)) ^ (p - 1) = ((2 : ZMod (p ^ 2)) ^ E) ^ j := by
      rw [← pow_mul, hj, mul_comm]
    rcases pm_pow hE2 j with h | h
    · rw [hpow, h]
    · exfalso
      have key : (2 : ZMod (p ^ 2)) ^ (p - 1) = -1 := by rw [hpow, h]
      have := congrArg φ key
      rw [_root_.map_pow, hφ2, hferm, _root_.map_neg, _root_.map_one] at this
      exact hne this.symm
  · intro hWief
    refine ⟨hE.1.1, ?_⟩
    obtain ⟨-, hE1⟩ := hE.1
    -- `2^E = ε + c` with `c ∈ p ℤ_{p²}`
    obtain ⟨ε, hε, hcast⟩ : ∃ ε : ZMod (p ^ 2), (ε = 1 ∨ ε = -1) ∧
        φ ((2 : ZMod (p ^ 2)) ^ E - ε) = 0 := by
      rcases hE1 with h | h
      · exact ⟨1, Or.inl rfl, by rw [_root_.map_sub, _root_.map_pow, hφ2, h, _root_.map_one,
          sub_self]⟩
      · exact ⟨-1, Or.inr rfl, by rw [_root_.map_sub, _root_.map_pow, hφ2, h, _root_.map_neg,
          _root_.map_one, sub_self]⟩
    obtain ⟨t, ht⟩ := zmod_cast_eq_zero hdvd _ hcast
    set c := (p : ZMod (p ^ 2)) * t with hc
    have hcc : c * c = 0 := by
      have : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, sq]
      rw [hc, show (p : ZMod (p ^ 2)) * t * ((p : ZMod (p ^ 2)) * t) =
        ((p * p : ℕ) : ZMod (p ^ 2)) * (t * t) by push_cast; ring, this, zero_mul]
    have h2E : (2 : ZMod (p ^ 2)) ^ E = ε + c := by rw [← ht]; ring
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hexp : (2 : ZMod (p ^ 2)) ^ (p - 1) = ε ^ (j' + 1) + ((j' : ZMod (p ^ 2)) + 1) * ε ^ j' * c := by
      rw [hj, mul_comm, pow_mul, h2E, add_pow_sq_zero _ _ hcc]
    rw [hWief] at hexp
    have hφc : φ c = 0 := by
      rw [hc, _root_.map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hεj : ε ^ (j' + 1) = 1 := by
      rcases pm_pow hε (j' + 1) with h | h
      · exact h
      · exfalso
        have := congrArg φ hexp
        rw [_root_.map_add, _root_.map_mul, hφc, mul_zero, add_zero, h, _root_.map_neg,
          _root_.map_one] at this
        exact hne this.symm
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
    -- `j` is a unit modulo `p²`
    have hjlt : j' + 1 < p := by
      have : j' + 1 ≤ p - 1 := Nat.le_of_dvd (by omega) ⟨E, hj⟩
      omega
    have hjcop : Nat.Coprime (j' + 1) (p ^ 2) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))))
    have hju : IsUnit ((j' : ZMod (p ^ 2)) + 1) := by
      have := (ZMod.isUnit_iff_coprime (j' + 1) (p ^ 2)).mpr hjcop
      simpa using this
    have hεu : IsUnit (ε ^ j') := (Units.mk ε ε hεε hεε).isUnit.pow j'
    have h0 : ((j' : ZMod (p ^ 2)) + 1) * ε ^ j' * c = 0 := by
      rw [hεj] at hexp; linear_combination -hexp
    rw [mul_assoc, hju.mul_right_eq_zero, hεu.mul_right_eq_zero] at h0
    rw [h2E, h0, add_zero]
    exact hε

/-- `prop:lift` (second sentence): in length `4`, an odd prime `p` is exceptional in Breuer's
sense iff `2^(p-1) ≡ 1 (mod p²)` (Wieferich prime to base `2`). -/
theorem prop_lift_four {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    BreuerExceptional p 4 ↔ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hodd2 : Odd (p ^ 2) := hodd.pow
  have hp1 : 1 < p := hp.one_lt
  have hp21 : 1 < p ^ 2 := by nlinarith
  have hpn : ¬ p ∣ 2 * 4 := by
    intro h
    have : p ∣ 2 ^ 3 := by simpa using h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
    exact hp2 this
  obtain ⟨E₁, hE₁⟩ := exists_E hodd
  obtain ⟨E₂, hE₂⟩ := exists_E hodd2
  have ha₁ : IsLeast (retSet p 4) (2 * E₁) :=
    (thm_four hodd hp1 hE₁ rfl).2.1
  have ha₂ : IsLeast (retSet (p ^ 2) 4) (2 * E₂) :=
    (thm_four hodd2 hp21 hE₂ rfl).2.1
  have hmain := prop_lift hp hpn ha₁ ha₂
  -- `E₁ ∣ E₂` and `E₂ ≤ E₁` when `E₁ ∈ pmSet p²`
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hE12 : 2 * E₁ ∣ 2 * E₂ := by
    obtain ⟨β, hβ⟩ := ha₂.1.2
    exact first_dvd ha₁ (rel_cast hdvd hβ)
  have hE1pos : 0 < E₁ := hE₁.1.1
  rw [← (E_mem_sq_iff hp hp2 hE₁), ← not_iff_not, ← hmain]
  constructor
  · intro h
    have : E₂ = p * E₁ := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [h]; ring)
    intro hmem
    have := hE₂.2 hmem
    nlinarith [hp.two_le]
  · intro hnot
    -- `E₂ ∈ {E₁, p E₁}` by `a₁ ∣ a₂ ∣ p a₁`
    obtain ⟨β₁, hβ₁⟩ := ha₁.1.2
    have h21 : 2 * E₂ ∣ p * (2 * E₁) :=
      first_dvd ha₂ (rel_lift le_rfl (rel_of_eq (pow_one p).symm hβ₁))
    obtain ⟨d, hd⟩ := hE12
    have hdp : d ∣ p := by
      rw [hd, mul_comm p] at h21
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h21
    rcases (Nat.dvd_prime hp).mp hdp with rfl | rfl
    · exfalso
      apply hnot
      have : E₂ = E₁ := by omega
      rw [← this]; exact hE₂.1
    · rw [hd]; ring

end Four

end DucciI
