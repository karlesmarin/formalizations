module
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic

/-!
# First returns from the reversal constraint when the shift order is odd


## Results and constructions

* `DucciOddOrder.first`
-/

@[expose] public section
namespace DucciOddOrder

theorem first {G : Type*} [Group G] [Finite G] (D H : G) (hc : Commute D H)
    (hr : ∀ a b : ℕ, D ^ a = H ^ b → H ^ (2 * b) = H ^ a)
    (ho : Odd (orderOf H)) :
    let w := orderOf (D ^ 2 * H⁻¹)
    let a := w * Nat.gcd (orderOf D) 2
    D ^ a = H ^ (((orderOf H + 1) / 2) * a) ∧ 0 < a ∧
      ∀ t b : ℕ, 0 < t → D ^ t = H ^ b → a ≤ t := by
  let q := (orderOf H + 1) / 2
  have hq : q * 2 = orderOf H + 1 := by
    obtain ⟨k, hk⟩ := ho
    unfold q
    omega
  have hs : (H ^ q) ^ 2 = H := by
    rw [← pow_mul, hq, pow_succ, pow_orderOf_eq_one, one_mul]
  let X := D * (H ^ q)⁻¹
  have hx : Commute D (H ^ q)⁻¹ := (hc.pow_right q).inv_right
  have hsq : X ^ 2 = D ^ 2 * H⁻¹ := by
    unfold X
    rw [hx.mul_pow, inv_pow, hs]
  have hpow (t : ℕ) : orderOf X ∣ t ↔ D ^ t = H ^ (q * t) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    unfold X
    rw [hx.mul_pow, inv_pow, mul_inv_eq_one, pow_mul]
  have hret (t b : ℕ) (h : D ^ t = H ^ b) : orderOf X ∣ t := by
    apply (hpow t).mpr
    calc
      D ^ t = H ^ b := h
      _ = ((H ^ q) ^ 2) ^ b := by rw [hs]
      _ = (H ^ (2 * b)) ^ q := by rw [← pow_mul, pow_right_comm]
      _ = (H ^ t) ^ q := by rw [hr t b h]
      _ = H ^ (q * t) := by rw [← pow_mul, Nat.mul_comm t q]
  have hfirst := (hpow (orderOf X)).mp dvd_rfl
  have hxd : orderOf X ∣ orderOf D :=
    hret _ 0 ((pow_orderOf_eq_one D).trans (pow_zero H).symm)
  have hdx : orderOf D ∣ orderOf X * orderOf H := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hfirst, pow_right_comm,
      pow_orderOf_eq_one, one_pow]
  have hg : Nat.gcd (orderOf D) 2 = Nat.gcd (orderOf X) 2 := by
    apply Nat.dvd_antisymm
    · have hp : Nat.Coprime (Nat.gcd (orderOf D) 2) (orderOf H) :=
        ho.coprime_two_left.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_gcd (hp.dvd_of_dvd_mul_right ((Nat.gcd_dvd_left _ _).trans hdx))
        (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hxd) (Nat.gcd_dvd_right _ _)
  have ha : orderOf (D ^ 2 * H⁻¹) * Nat.gcd (orderOf D) 2 = orderOf X := by
    rw [← hsq, orderOf_pow, hg, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  dsimp only
  rw [ha]
  exact ⟨hfirst, orderOf_pos X, fun t b ht h => Nat.le_of_dvd ht (hret t b h)⟩

end DucciOddOrder
