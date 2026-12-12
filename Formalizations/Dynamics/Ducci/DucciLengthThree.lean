module
public import Formalizations.Dynamics.Ducci.DucciFullOrder
public import Formalizations.Dynamics.Ducci.DucciFourier
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.LinearCombination

/-!
# Shift counts at length three for primes greater than three


## Results and constructions

* `DucciLengthThree.card`
-/

@[expose] public section
namespace DucciLengthThree
open DucciReversal DucciReturn DucciRadical

theorem card {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ 6) :
    (B p 3).ncard = if 3 ∣ orderOf (2 : ZMod p) then 1 else 3 := by
  have hc := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h : p ∣ 3 => hp (h.trans (by decide)))
  have ht := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h : p ∣ 2 => hp (h.trans (by decide)))
  have : NeZero ((3 : ℕ) : ZMod p) := ⟨((ZMod.isUnit_iff_coprime 3 p).mpr hc.symm).ne_zero⟩
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) 3
  have ho : orderOf (H p 3) = 3 := DucciPrimeOrder.full le_rfl hp
  let P := orderOf (2 : ZMod p)
  let W := D p 3 ^ 2 * (H p 3)⁻¹
  let a := orderOf W * Nat.gcd (orderOf (D p 3)) 2
  have hf : First p 3 a (2*a) := by
    have h := DucciReturn.odd p 3 (by rw [ho]; decide)
    rw [ho] at h
    exact h
  have ht' : (2 : ZMod p) ≠ 0 := by
    simpa using ((ZMod.isUnit_iff_coprime 2 p).mpr ht.symm).ne_zero
  have h2 : (1 : AlgebraicClosure (ZMod p)) + 1 ≠ 0 := by
    simpa only [one_add_one_eq_two, map_ofNat] using (map_ne_zero f).mpr ht'
  have hPa : P ∣ a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply f.injective
    simpa only [one_add_one_eq_two, map_pow, map_ofNat, map_one, one_pow] using
      (DucciFourier.rel f hz hc a _).mp hf.1 1 (one_pow _) h2
  have hr : D p 3 ^ (2*P) = H p 3 ^ P := by
    apply (rel_iff p 3 _ _).mp
    apply (DucciFourier.rel f hz hc _ _).mpr
    intro w hw _
    by_cases hw1 : w = 1
    · subst w
      have hh : (2 : AlgebraicClosure (ZMod p))^P = 1 := by
        simpa only [map_pow, map_ofNat, map_one] using congrArg f (pow_orderOf_eq_one (2 : ZMod p))
      rw [Nat.mul_comm, pow_mul, one_add_one_eq_two, hh, one_pow, one_pow]
    · have hsq : (1+w)^2 = w := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hw1)
        linear_combination hw
      rw [pow_mul, hsq]
  have hwP : orderOf W ∣ P := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [DucciFirstReturn.even_return_factorization _ _ commute] at hr
    exact mul_right_cancel (hr.trans (one_mul _).symm)
  have haP : a ∣ P*2 := Nat.mul_dvd_mul hwP (Nat.gcd_dvd_right _ _)
  rw [DucciFullOrder.card hf ho]
  by_cases h : 3 ∣ P
  · rw [ite_eq_left h, Nat.gcd_eq_left (dvd_mul_of_dvd_right (h.trans hPa) 2)]
  · have hh : ¬ 3 ∣ 2*a := by
      intro hd
      have ha : 3 ∣ a := by omega
      exact h (by have := ha.trans haP; omega)
    rw [ite_eq_right h, (Nat.prime_three.coprime_iff_not_dvd.mpr hh).gcd_eq_one, Nat.div_one]
end DucciLengthThree
