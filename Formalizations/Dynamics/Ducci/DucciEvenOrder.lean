module

public import Formalizations.Dynamics.Ducci.DucciFirstReturn
public import Mathlib.Algebra.Ring.Parity

/-!
# First returns from the reversal constraint when the shift order is even


## Results and constructions

* `DucciEvenOrder.order_dvd_return`
* `DucciEvenOrder.first`
-/

@[expose] public section
namespace DucciEvenOrder

open DucciFirstReturn
open scoped Classical

/-- Every return time is a multiple of the order of the symmetric operator. -/
theorem order_dvd_return {G : Type*} [Group G] (D H : G) (hc : Commute D H)
    (hr : ∀ a b : ℕ, D ^ a = H ^ b → H ^ (2 * b) = H ^ a)
    {t b : ℕ} (ht : D ^ t = H ^ b) : orderOf (D ^ 2 * H⁻¹) ∣ t := by
  have hret : D ^ (2 * t) = H ^ t := by
    rw [Nat.mul_comm 2 t, pow_mul, ht, ← pow_mul, Nat.mul_comm b 2, hr t b ht]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using (even_return_iff_phase D H hc t t).mp hret

private theorem involution {G : Type*} [Group G] [Finite G] (H x : G)
    (hx : x ∈ Subgroup.zpowers H) (h2 : x ^ 2 = 1) (hne : x ≠ 1) :
    x = H ^ (orderOf H / 2) := by
  obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hx)
  have hlt := Finset.mem_range.mp hi
  change H ^ i = x at hi'
  have hpos : i ≠ 0 := by
    intro hi0
    apply hne
    rw [← hi', hi0, pow_zero]
  have hd : orderOf H ∣ i * 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul, hi', h2])
  have heq : i * 2 = orderOf H := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
  rw [← hi', show orderOf H / 2 = i by omega]

/-- The first positive return and a shift exponent when the shift has even order. -/
theorem first {G : Type*} [Group G] [Finite G] (D H : G) (hc : Commute D H)
    (hr : ∀ a b : ℕ, D ^ a = H ^ b → H ^ (2 * b) = H ^ a) (he : Even (orderOf H)) :
    let W := D ^ 2 * H⁻¹
    let w := orderOf W
    let h := orderOf H
    let C := Even w ∧ W ^ (w / 2) = H ^ (h / 2)
    let a := if C then w else 2 * w
    let β := if C then (w + h) / 2 else w
    D ^ a = H ^ β ∧ 0 < a ∧ ∀ t b : ℕ, 0 < t → D ^ t = H ^ b → a ≤ t := by
  intro W w h C a β
  have hw : 0 < w := orderOf_pos W
  unfold a β
  by_cases hC : C
  · rw [ite_eq_left hC, ite_eq_left hC]
    refine ⟨?_, hw, fun t b ht hret => Nat.le_of_dvd ht (order_dvd_return D H hc hr hret)⟩
    obtain ⟨k, hk⟩ := hC.1
    calc
      D ^ w = D ^ (2 * (w / 2)) := by rw [show 2 * (w / 2) = w by omega]
      _ = H ^ (h / 2 + w / 2) := even_return_of_phase D H hc (w / 2) (h / 2) hC.2
      _ = H ^ ((w + h) / 2) := by rw [show h / 2 + w / 2 = (w + h) / 2 by omega]
  · rw [ite_eq_right hC, ite_eq_right hC]
    refine ⟨?_, by omega, ?_⟩
    · rw [even_return_factorization D H hc w, show W ^ w = 1 from pow_orderOf_eq_one W, one_mul]
    intro t b ht hret
    by_contra hlt
    have hd : w ∣ t := order_dvd_return D H hc hr hret
    have htw : t = w := Nat.eq_of_dvd_of_lt_two_mul ht.ne' hd (by omega)
    rw [htw] at hret
    have hmod : (2 * b) % 2 = w % 2 :=
      (pow_eq_pow_iff_modEq.mp (hr w b hret)).of_dvd he.two_dvd
    have hdouble : 2 * (w / 2) = w := by omega
    apply hC
    refine ⟨⟨w / 2, by omega⟩, involution H (W ^ (w / 2)) ?_ ?_ ?_⟩
    · have hp : W ^ (w / 2) = H ^ b * (H ^ (w / 2))⁻¹ :=
        (even_return_iff_phase D H hc (w / 2) b).mp (by rw [hdouble, hret])
      rw [hp]
      exact (Subgroup.zpowers H).mul_mem (Subgroup.npow_mem_zpowers H b)
        ((Subgroup.zpowers H).inv_mem (Subgroup.npow_mem_zpowers H _))
    · rw [← pow_mul, Nat.mul_comm (w / 2) 2, hdouble]
      exact pow_orderOf_eq_one W
    · intro heq
      have hd' : w ∣ w / 2 := orderOf_dvd_iff_pow_eq_one.mpr heq
      have := Nat.le_of_dvd (by omega : 0 < w / 2) hd'
      omega

end DucciEvenOrder
