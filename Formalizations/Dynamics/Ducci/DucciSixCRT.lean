module
public import Mathlib.Data.ZMod.Basic
public import Formalizations.Dynamics.Ducci.DucciReduce

/-!
# Combining local return criteria and signs at length six


## Results and constructions

* `DucciSixCRT.rel_mul`
* `DucciSixCRT.rel`
* `DucciSixCRT.sign`
-/

@[expose] public section
namespace DucciSixCRT
open Papers.arxiv_2502_03345 DucciStride DucciReduce
theorem rel_mul {r s n a b : ℕ} [NeZero r] [NeZero s] (hc : Nat.Coprime r s) :
    Rel (r * s) n a b ↔ Rel r n a b ∧ Rel s n a b := by
  refine ⟨fun h => ⟨down (Nat.dvd_mul_right r s) h, down (Nat.dvd_mul_left s r) h⟩, ?_⟩
  rintro ⟨hr, hs⟩ x
  apply sub_eq_zero.mp
  let z := map^[a] x.val - shift^[b] x.val
  change z = 0
  funext i
  have hd {q : ℕ} [NeZero q] (d : q ∣ r * s) (h : Rel q n a b) : q ∣ (z i).val := by
    have hz : castTuple d z = 0 := by
      unfold z
      rw [_root_.map_sub, sub_eq_zero, ← map_iterate_castTuple, ← shiftZPow_ofNat,
        ← shiftZPow_castTuple, shiftZPow_ofNat]
      exact h ⟨_, cycle_cast d x⟩
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val]
    exact congrFun hz i
  have ht := hc.mul_dvd_of_dvd_of_dvd (hd (Nat.dvd_mul_right r s) hr)
    (hd (Nat.dvd_mul_left s r) hs)
  exact (ZMod.natCast_zmod_val (z i)).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr ht)

theorem rel (k l u a b : ℕ) [NeZero u] (hu : Nat.Coprime u 6) :
    Rel (2 ^ k * 3 ^ l * u) 6 a b ↔ Rel (2 ^ k) 6 a b ∧ Rel (3 ^ l) 6 a b ∧ Rel u 6 a b := by
  have h2 := hu.symm.of_dvd_left (by decide : 2 ∣ 6)
  have h3 := hu.symm.of_dvd_left (by decide : 3 ∣ 6)
  have h23 : Nat.Coprime (2 ^ k) (3 ^ l) :=
    ((by decide : Nat.Coprime 2 3).pow_left k).pow_right l
  rw [rel_mul ((h2.pow_left k).mul_left (h3.pow_left l)), rel_mul h23, and_assoc]

theorem sign (k u e δ : ℕ) (hu : Nat.Coprime u 6) :
    (3 : ZMod (2 ^ (k + 1) * u)) ^ e = (-1) ^ δ ↔
      (3 : ZMod (2 ^ (k + 1))) ^ e = (-1) ^ δ ∧ (3 : ZMod u) ^ e = (-1) ^ δ := by
  have hc := (hu.symm.of_dvd_left (by decide : 2 ∣ 6)).pow_left (k + 1)
  rw [← (ZMod.chineseRemainder hc).injective.eq_iff]
  simp [Prod.ext_iff, map_ofNat]

end DucciSixCRT
