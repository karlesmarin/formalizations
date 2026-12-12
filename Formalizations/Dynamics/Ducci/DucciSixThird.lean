module
public import Formalizations.Dynamics.Ducci.DucciSixSize
public import Mathlib.Data.Nat.GCD.Prime

/-!
# An order criterion for divisibility of the length-six shift count by three


## Results and constructions

* `DucciSixThird.criterion`
* `DucciSixThird.prime`
-/

@[expose] public section
namespace DucciSixThird
open DucciRadical DucciSixFirst DucciSignedOrder

private theorem gcd (e δ : ℕ) :
    3 ∣ 6 / Nat.gcd 6 (e+3*δ) ↔ ¬ 3 ∣ e := by
  let d := Nat.gcd 6 (e+3*δ)
  have hd : d ∣ 6 := Nat.gcd_dvd_left _ _
  have h : 3 ∣ d ↔ 3 ∣ e := by
    rw [Nat.dvd_gcd_iff, and_iff_right (by decide : 3 ∣ 6),
      ← Nat.dvd_add_iff_left (Nat.dvd_mul_right 3 δ)]
  rw [← h, Nat.dvd_div_iff_mul_dvd hd, Nat.mul_comm d 3]
  change 3 * d ∣ 3 * 2 ↔ ¬ 3 ∣ d
  rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
  exact ⟨fun h2 h3 => (by decide : ¬ 3 ∣ 2) (h3.trans h2),
    fun h3 => (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hd⟩

private theorem three {a b : ℕ} (hab : a ∣ b) (hba : b ∣ a*2) : 3 ∣ a ↔ 3 ∣ b :=
  ⟨fun h => h.trans hab, fun h => by have := h.trans hba; omega⟩

theorem criterion {p : ℕ} [NeZero p] (hp : Nat.Coprime p 6) (hp1 : 1 < p) :
    3 ∣ (B p 6).ncard ↔ ¬ 3 ∣ orderOf (2 : ZMod p) ∧ ¬ 3 ∣ orderOf (3 : ZMod p) := by
  obtain ⟨δ, hz, _, hs, _⟩ := first 0 0 p hp
  have hc := (DucciSixSize.card 0 0 p hp (by simpa using hp1) δ hz hs).1
  simp only [pow_zero, one_mul, E, Nat.lcm_one_right, M, ite_true] at hc
  have h4 : 3 ∣ orderOf (4 : ZMod p) ↔ 3 ∣ orderOf (2 : ZMod p) := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    apply three (orderOf_pow_dvd 2)
    rw [orderOf_dvd_iff_pow_eq_one, Nat.mul_comm, pow_mul, pow_orderOf_eq_one]
  have h3 : 3 ∣ period p (cop 0 p hp) ↔ 3 ∣ orderOf (3 : ZMod p) := by
    apply three
    · exact (period_dvd_iff _ _ _).mpr ⟨0, by rw [pow_zero, pow_orderOf_eq_one]⟩
    · obtain ⟨j, hj⟩ := (period_dvd_iff p (cop 0 p hp) _).mp dvd_rfl
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hj, pow_right_comm, neg_one_sq, one_pow]
  rw [hc, gcd, Nat.prime_three.dvd_lcm, h4, h3, not_or]

theorem prime {p : ℕ} [Fact p.Prime] (hp : Nat.Coprime p 6) :
    3 ∣ (B p 6).ncard ↔ ¬ 3 ∣ orderOf (2 : ZMod p) ∧ ¬ 3 ∣ orderOf (3 : ZMod p) :=
  criterion hp (Fact.out : p.Prime).one_lt
end DucciSixThird
