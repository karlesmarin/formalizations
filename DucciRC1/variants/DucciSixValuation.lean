module
public import Formalizations.Dynamics.Ducci.DucciSixSize
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace DucciSixValuation
open DucciSixFirst DucciRadical
variable {p : ℕ} [Fact p.Prime]

theorem twice (hp : Nat.Coprime p 6) :
    2 * E 0 0 p hp = Nat.lcm 2 (Nat.lcm (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p))) := by
  have hd (t : ℕ) : E 0 0 p hp ∣ t ↔
      (orderOf (2 : ZMod p) ∣ 2*t ∧ orderOf (3 : ZMod p) ∣ 2*t) := by
    rw [E, pow_zero, Nat.lcm_one_right, Nat.lcm_dvd_iff, DucciSignedOrder.period_dvd_iff,
      orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one,
      pow_mul (2 : ZMod p), show (2 : ZMod p)^2 = 4 by norm_num,
      Nat.mul_comm 2 t, pow_mul (3 : ZMod p), sq_eq_one_iff]
    apply and_congr_right'
    change (∃ δ : ℕ, (3 : ZMod p)^t = (-1)^δ) ↔ _
    constructor
    · rintro ⟨δ, hδ⟩
      rw [hδ, neg_one_pow_eq_ite]
      split <;> simp
    · rintro (h|h)
      · exact ⟨0, by rwa [pow_zero]⟩
      · exact ⟨1, by rwa [pow_one]⟩
  apply Nat.dvd_antisymm
  · let d := Nat.lcm (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p))
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_left 2 d
    rw [hk]
    apply Nat.mul_dvd_mul_left
    exact (hd k).mpr (Nat.lcm_dvd_iff.mp (hk ▸ Nat.dvd_lcm_right 2 d))
  · exact Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.lcm_dvd_iff.mpr ((hd _).mp dvd_rfl))

private theorem vmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a*b) = padicValNat 2 a + padicValNat 2 b := by
  simp only [Nat.padicValNat_def, Nat.multiplicity_mul ha hb]

private theorem vself : padicValNat 2 2 = 1 := by
  rw [Nat.padicValNat_def, Nat.multiplicity_self (by decide : 1 < 2)]

private theorem vdvd {a : ℕ} (ha : a ≠ 0) : 2 ∣ a ↔ padicValNat 2 a ≠ 0 := by
  rw [Nat.padicValNat_def]
  exact dvd_iff_multiplicity_ne_zero ha

private theorem val_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (Nat.lcm a b) = max (padicValNat 2 a) (padicValNat 2 b) := by
  simp only [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two, Nat.factorization_lcm ha hb,
    Finsupp.sup_apply]

private theorem half {d e : ℕ} (he : e ≠ 0) (hd : d ∣ 2*e) :
    d ∣ e ↔ padicValNat 2 d ≤ padicValNat 2 e := by
  obtain ⟨k, hk⟩ := hd
  have hne : d*k ≠ 0 := by rw [← hk]; positivity
  have h := congrArg (padicValNat 2) hk
  rw [vmul (by decide) he, vself,
    vmul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at h
  have hdiv : d ∣ e ↔ 2 ∣ k := by
    constructor
    · rintro ⟨t, rfl⟩
      rw [Nat.mul_left_comm] at hk
      exact ⟨t, (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)) hk).symm⟩
    · rintro ⟨t, rfl⟩
      rw [Nat.mul_left_comm d] at hk
      exact ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk⟩
  rw [hdiv, vdvd (right_ne_zero_of_mul hne)]
  omega

private theorem classes (b : ℕ) : 2 ∣ 6 / Nat.gcd 6 b ↔ ¬ 2 ∣ b := by
  rw [Nat.gcd_rec]
  generalize he : b % 6 = k
  have hk : k < 6 := by rw [← he]; exact Nat.mod_lt _ (by decide)
  interval_cases k <;> norm_num <;> omega

theorem criterion (hp : Nat.Coprime p 6) :
    let r := padicValNat 2 (orderOf (2 : ZMod p))
    let s := padicValNat 2 (orderOf (3 : ZMod p))
    2 ∣ (B p 6).ncard ↔ (s = 0 ∧ r ≤ 1) ∨ (2 ≤ s ∧ r ≤ s) := by
  intro r s
  have hp1 := (Fact.out : p.Prime).one_lt
  have h2 := hp.symm.of_dvd_left (by decide : 2 ∣ 6)
  have h3 := hp.symm.of_dvd_left (by decide : 3 ∣ 6)
  have h2' : orderOf (2 : ZMod p) ≠ 0 :=
    (show IsUnit (2 : ZMod p) by simpa using (ZMod.isUnit_iff_coprime 2 p).mpr h2).isOfFinOrder.orderOf_pos.ne'
  have h3' : orderOf (3 : ZMod p) ≠ 0 :=
    (show IsUnit (3 : ZMod p) by simpa using (ZMod.isUnit_iff_coprime 3 p).mpr h3).isOfFinOrder.orderOf_pos.ne'
  let e := E 0 0 p hp
  have he : e ≠ 0 := (pos 0 0 p hp).ne'
  obtain ⟨δ, hz, hδ, hs, _⟩ := first 0 0 p hp
  have hc : (B p 6).ncard = 6 / Nat.gcd 6 (e + 3*δ) := by
    simpa only [pow_zero, one_mul] using
      (DucciSixSize.card 0 0 p hp (by simpa only [pow_zero, one_mul] using hp1) δ hz hs).1
  have hd : orderOf (3 : ZMod p) ∣ 2*e := by
    unfold e
    rw [twice hp]
    exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  have hsign : δ = 0 ↔ s ≤ padicValNat 2 e := by
    change (3 : ZMod p)^e = (-1)^δ at hs
    rw [← half he hd, orderOf_dvd_iff_pow_eq_one, hs]
    have hn : (-1 : ZMod p) ≠ 1 := by
      rw [Ne, ZMod.neg_one_eq_one_iff]
      have hnp : p ≠ 2 := by intro h; rw [h] at h2; revert h2; decide
      omega
    interval_cases δ <;> simp [hn]
  have hv : 1 + padicValNat 2 e = max 1 (max r s) := by
    have hh := congrArg (padicValNat 2) (twice hp)
    rw [vmul (by decide) he, vself,
      val_lcm (by decide) (Nat.lcm_pos h2'.bot_lt h3'.bot_lt).ne', vself,
      val_lcm h2' h3'] at hh
    exact hh
  rw [hc, classes]
  have hpar : 2 ∣ e ↔ padicValNat 2 e ≠ 0 := vdvd he
  omega
end DucciSixValuation
#print axioms DucciSixValuation.twice
#print axioms DucciSixValuation.criterion
