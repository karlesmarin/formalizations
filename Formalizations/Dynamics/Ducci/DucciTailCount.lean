module
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.Index

/-!
# Uniform bounds on exceptional residue classes at prime powers


## Results and constructions

* `DucciTailCount.bound`
* `DucciTailCount.cyclic`
* `DucciTailCount.prime_power`
-/

@[expose] public section
namespace DucciTailCount
theorem bound {G : Type*} [CommGroup G] [Finite G] {F : ℕ} (hF : 0 < F)
    (x : G) (hx : Nat.card G ≤ 2 * orderOf x) :
    Nat.card {u : G // u^F = 1} ≤ 2 * F := by
  let f : G →* G := powMonoidHom F
  let y : f.range := ⟨f x, x, rfl⟩
  have he : orderOf y = orderOf (x^F) :=
    (orderOf_injective f.range.subtype Subtype.val_injective y).symm
  have hd : orderOf x ≤ Nat.card f.range * F := by
    have hg := Nat.gcd_dvd_left (orderOf x) F
    have h := (orderOf_le_card (x := y))
    rw [he, orderOf_pow] at h
    exact (Nat.div_mul_cancel hg).symm.le.trans (Nat.mul_le_mul h
      (Nat.le_of_dvd hF (Nat.gcd_dvd_right _ _)))
  change Nat.card f.ker ≤ 2 * F
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := f.range))
  rw [Subgroup.card_ker_mul_card_range, Nat.mul_assoc, Nat.mul_comm F]
  exact hx.trans (Nat.mul_le_mul_left 2 hd)

theorem cyclic {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] {F : ℕ} (hF : 0 < F) :
    Nat.card {u : G // u^F = 1} ≤ 2 * F := by
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  exact bound hF x (by omega)

theorem prime_power {p F : ℕ} (hp : Nat.Prime p) (hF : 0 < F) (k : ℕ) :
    Nat.card {u : (ZMod (p^k))ˣ // u^F = 1} ≤ 2 * F := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hh : p = 2
  · subst p
    match k with
    | 0 => have := ZMod.isCyclic_units_one; exact cyclic (G := (ZMod 1)ˣ) hF
    | 1 => have := ZMod.isCyclic_units_two; exact cyclic (G := (ZMod 2)ˣ) hF
    | k+2 =>
      let x : (ZMod (2^(k+2)))ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right _)
      have he : orderOf x = 2^k := by
        rw [← orderOf_units]
        simpa [x] using ZMod.orderOf_five k
      apply bound hF x
      rw [he, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ Nat.prime_two, pow_succ' 2 k, Nat.mul_one]
  · have := ZMod.isCyclic_units_of_prime_pow p hp hh k
    exact cyclic hF
end DucciTailCount
