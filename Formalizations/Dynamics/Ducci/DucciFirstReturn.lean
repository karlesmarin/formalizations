/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Find

/-!
# Least positive returns to a subgroup and the factorization at even times


## Results and constructions

* `DucciFirstReturn.subgroup_first_return`
* `DucciFirstReturn.subgroup_first_return_isLeast`
* `DucciFirstReturn.even_return_factorization`
* `DucciFirstReturn.even_return_of_phase`
* `DucciFirstReturn.even_return_iff_phase`
* `DucciFirstReturn.reversal_return_constraint`
* `DucciFirstReturn.reversal_return_modEq`
-/

@[expose] public section

namespace DucciFirstReturn

open Classical in
theorem subgroup_first_return {G : Type*} [Group G] [Finite G]
    (x : G) (H : Subgroup G) :
    ∃ a : ℕ, 0 < a ∧ ∀ t : ℕ, x ^ t ∈ H ↔ a ∣ t := by
  have hex : ∃ t : ℕ, 0 < t ∧ x ^ t ∈ H :=
    ⟨orderOf x, orderOf_pos x, (pow_orderOf_eq_one x) ▸ H.one_mem⟩
  let a := Nat.find hex
  have ha : 0 < a ∧ x ^ a ∈ H := Nat.find_spec hex
  refine ⟨a, ha.1, fun t => ⟨?_, ?_⟩⟩
  · intro ht
    have hq : x ^ (a * (t / a)) ∈ H := by
      rw [pow_mul]
      exact H.pow_mem ha.2 _
    have hprod : x ^ (a * (t / a)) * x ^ (t % a) ∈ H := by
      rw [← pow_add, add_comm, Nat.mod_add_div]
      exact ht
    have hr : x ^ (t % a) ∈ H := by
      have h := H.mul_mem (H.inv_mem hq) hprod
      simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h
    by_contra hn
    have hpos : 0 < t % a := Nat.pos_of_ne_zero (fun hz => hn (Nat.dvd_of_mod_eq_zero hz))
    have hmin : a ≤ t % a := Nat.find_min' hex ⟨hpos, hr⟩
    exact (Nat.not_lt_of_ge hmin) (Nat.mod_lt t ha.1)
  · rintro ⟨k, rfl⟩
    rw [pow_mul]
    exact H.pow_mem ha.2 k

theorem subgroup_first_return_isLeast {G : Type*} [Group G] [Finite G]
    (x : G) (H : Subgroup G) :
    ∃ a : ℕ, IsLeast {t : ℕ | 0 < t ∧ x ^ t ∈ H} a := by
  obtain ⟨a, ha, hmem⟩ := subgroup_first_return x H
  exact ⟨a, ⟨ha, (hmem a).2 (dvd_refl a)⟩,
    fun _ ht => Nat.le_of_dvd ht.1 ((hmem _).1 ht.2)⟩

theorem even_return_factorization {G : Type*} [Group G]
    (D H : G) (hDH : Commute D H) (e : ℕ) :
    D ^ (2 * e) = (D ^ 2 * H⁻¹) ^ e * H ^ e := by
  have hD2H : Commute (D ^ 2) H := hDH.pow_left 2
  have hD2Hi : Commute (D ^ 2) H⁻¹ := hD2H.inv_right
  have hW : Commute (D ^ 2 * H⁻¹) H := by
    rw [Commute]
    calc
      (D ^ 2 * H⁻¹) * H = D ^ 2 := by simp [mul_assoc]
      _ = (D ^ 2 * H) * H⁻¹ := by simp [mul_assoc]
      _ = (H * D ^ 2) * H⁻¹ := by rw [hD2H.eq]
      _ = H * (D ^ 2 * H⁻¹) := by simp [mul_assoc]
  calc
    D ^ (2 * e) = (D ^ 2) ^ e := by rw [pow_mul]
    _ = ((D ^ 2 * H⁻¹) * H) ^ e := by simp [mul_assoc]
    _ = (D ^ 2 * H⁻¹) ^ e * H ^ e := hW.mul_pow e

theorem even_return_of_phase {G : Type*} [Group G]
    (D H : G) (hDH : Commute D H) (e b : ℕ)
    (hphase : (D ^ 2 * H⁻¹) ^ e = H ^ b) :
    D ^ (2 * e) = H ^ (b + e) := by
  rw [even_return_factorization D H hDH e, hphase, ← pow_add]

theorem even_return_iff_phase {G : Type*} [Group G]
    (D H : G) (hDH : Commute D H) (e b : ℕ) :
    D ^ (2 * e) = H ^ b ↔
      (D ^ 2 * H⁻¹) ^ e = H ^ b * (H ^ e)⁻¹ := by
  constructor
  · intro hret
    rw [even_return_factorization D H hDH e] at hret
    calc
      (D ^ 2 * H⁻¹) ^ e = ((D ^ 2 * H⁻¹) ^ e * H ^ e) * (H ^ e)⁻¹ := by
        simp [mul_assoc]
      _ = H ^ b * (H ^ e)⁻¹ := by rw [← hret]
  · intro hphase
    rw [even_return_factorization D H hDH e, hphase]
    simp [mul_assoc]

theorem reversal_return_constraint {G : Type*} [CommGroup G]
    (σ : G ≃* G) (D H : G) (a b : ℕ)
    (hσD : σ D = H⁻¹ * D) (hσH : σ H = H⁻¹)
    (hret : D ^ a = H ^ b) :
    H ^ (2 * b) = H ^ a := by
  have hσret := congrArg σ hret
  rw [map_pow, map_pow, hσD, hσH, mul_pow] at hσret
  rw [hret] at hσret
  have hphase : H ^ b = H ^ a * (H⁻¹) ^ b := by
    calc
      H ^ b = H ^ a * ((H⁻¹) ^ a * H ^ b) := by simp
      _ = H ^ a * (H⁻¹) ^ b := by rw [hσret]
  calc
    H ^ (2 * b) = H ^ b * H ^ b := by
      rw [show 2 * b = b + b by omega, pow_add]
    _ = H ^ b * (H ^ a * (H⁻¹) ^ b) := by rw [hphase]
    _ = H ^ a := by simp

theorem reversal_return_modEq {G : Type*} [CommGroup G] [Finite G]
    (σ : G ≃* G) (D H : G) (a b : ℕ)
    (hσD : σ D = H⁻¹ * D) (hσH : σ H = H⁻¹)
    (hret : D ^ a = H ^ b) :
    a ≡ 2 * b [MOD orderOf H] := by
  exact (pow_eq_pow_iff_modEq.mp
    (reversal_return_constraint σ D H a b hσD hσH hret)).symm

end DucciFirstReturn
