/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Formalizations.Dynamics.Ducci.FormalPapers.EvenLength
public import Formalizations.Dynamics.Ducci.DucciHClosed
public import Formalizations.Dynamics.Ducci.DucciFirstReturn
public import Formalizations.Dynamics.Ducci.DucciWPowers
public import Formalizations.Dynamics.Ducci.DucciShiftCriteria
public import Formalizations.Dynamics.Ducci.DucciRamification
public import Formalizations.Dynamics.Ducci.DucciJointCount
public import Formalizations.Dynamics.Ducci.DucciTransient
public import Formalizations.Dynamics.Ducci.DucciJointTheorem
public import Formalizations.Dynamics.Ducci.DucciTransientComplete
public import Formalizations.Dynamics.Ducci.DucciFitting
public import Formalizations.Dynamics.Ducci.DucciIntrinsic
public import Formalizations.Dynamics.Ducci.DucciTupleSmith
public import Formalizations.Dynamics.Ducci.DucciMoebius
public import Formalizations.Dynamics.Ducci.DucciIntegralDiagonal
public import Formalizations.Dynamics.Ducci.DucciReversal
public import Formalizations.Dynamics.Ducci.DucciWeight
public import Formalizations.Dynamics.Ducci.DucciStride
public import Formalizations.Dynamics.Ducci.DucciAddLift
public import Formalizations.Dynamics.Ducci.DucciReduce
public import Formalizations.Dynamics.Ducci.DucciPrimeDescent
public import Formalizations.Dynamics.Ducci.DucciRamified
public import Formalizations.Dynamics.Ducci.DucciReturn
public import Formalizations.Dynamics.Ducci.DucciTailCover
public import Formalizations.Dynamics.Ducci.DucciTailCount
public import Formalizations.Dynamics.Ducci.DucciSixDistribution
public import Formalizations.Dynamics.Ducci.DucciSixValuation
public import Formalizations.Dynamics.Ducci.DucciSixThird
public import Formalizations.Dynamics.Ducci.DucciJointDensity
public import Formalizations.Dynamics.Ducci.DucciFrobTest
public import Formalizations.Dynamics.Ducci.DucciProjected
public import Formalizations.Dynamics.Ducci.DucciFrob
public import Formalizations.Dynamics.Ducci.DucciTail
public import Formalizations.Dynamics.Ducci.DucciSmallDensity
public import Formalizations.Dynamics.Ducci.DucciLengthThree
public import Formalizations.Dynamics.Ducci.DucciFour
public import Formalizations.Dynamics.Ducci.DucciPrimeDensity
public import Formalizations.Dynamics.Ducci.DucciDensity
public import Formalizations.Dynamics.Ducci.DucciSixDensity
public import Formalizations.Dynamics.Ducci.DucciPrimeReturn
public import Formalizations.Dynamics.Ducci.DucciFourier
public import Formalizations.Dynamics.Ducci.DucciRatios
public import Formalizations.Dynamics.Ducci.DucciPhase
public import Formalizations.Dynamics.Ducci.DucciSixSize
public import Formalizations.Dynamics.Ducci.DucciPrimeOrder
public import Formalizations.Dynamics.Ducci.DucciRatioOrder
public import Formalizations.Dynamics.Ducci.DucciSixFirst
public import Formalizations.Dynamics.Ducci.DucciFullOrder
public import Formalizations.Dynamics.Ducci.DucciPureThree
public import Formalizations.Dynamics.Ducci.DucciSixCriterion
public import Formalizations.Dynamics.Ducci.DucciSixCoprime
public import Formalizations.Dynamics.Ducci.DucciSixLocal
public import Formalizations.Dynamics.Ducci.DucciSixCRT
public import Formalizations.Dynamics.Ducci.DucciSixParity
public import Formalizations.Dynamics.Ducci.DucciSignedOrder
public import Formalizations.Dynamics.Ducci.DucciSixWitness
public import Formalizations.Dynamics.Ducci.DucciThreeValuation
public import Formalizations.Dynamics.Ducci.DucciSigns
public import Formalizations.Dynamics.Ducci.DucciSixStable
public import Formalizations.Dynamics.Ducci.DucciAnnihilator
public import Formalizations.Dynamics.Ducci.DucciActions
public import Formalizations.Dynamics.Ducci.DucciRadical
public import Formalizations.Dynamics.Ducci.DucciCRT
public import Formalizations.Dynamics.Ducci.DucciRadPrep
public import Formalizations.Dynamics.Ducci.DucciLocalLift
public import Formalizations.Dynamics.Ducci.DucciSmithKernel
public import Formalizations.Dynamics.Ducci.DucciSmithTransport
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Ducci shifts on the periodic tuples of Formal Papers

* `evenPrimePowHClosed` establishes the even-length prime-power identity.
* `fourTwoPrimeWeak` establishes the length-four two-prime identity for primes other than 3.

These are the propositions of Google DeepMind Formal Papers, arXiv:2502.03345,
commit 9723d7c647bd42b3c8f451f3913d535195da94a2, Apache-2.0.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciFormalPapers

private noncomputable def stable (m n : ℕ) [NeZero m] :
    Submodule (ZMod m) (Fin n → ZMod m) where
  carrier := {u | (map^[maxPer m n]) u = u}
  zero_mem' := map_iterate_zero _
  add_mem' := by
    intro u v hu hv
    change (map^[maxPer m n]) u = u at hu
    change (map^[maxPer m n]) v = v at hv
    change (map^[maxPer m n]) (u + v) = u + v
    rw [map_iterate_add, hu, hv]
  smul_mem' := by
    intro a u hu
    change (map^[maxPer m n]) u = u at hu
    change (map^[maxPer m n]) (a • u) = a • u
    rw [map_iterate_smul, hu]

private noncomputable def shiftOnStable (m n : ℕ) [NeZero m] :
    Module.End (ZMod m) (stable m n) :=
  (shiftLinear (R := ZMod m)).restrict fun u hu => by
    change (map^[maxPer m n]) u = u at hu
    change (map^[maxPer m n]) (shift u) = shift u
    rw [← shiftZPow_one, map_iterate_shiftZPow, hu]

private theorem coe_shiftOnStable {m n : ℕ} [NeZero m] (v : stable m n) :
    (shiftOnStable m n v : Fin n → ZMod m) = shift v := rfl

private theorem coe_D_onStable {m n : ℕ} [NeZero m] (v : stable m n) :
    (((1 + shiftOnStable m n) v : stable m n) : Fin n → ZMod m) = map v := rfl

private theorem coe_pow_onStable {m n : ℕ} [NeZero m]
    (F : Module.End (ZMod m) (stable m n)) (f : (Fin n → ZMod m) → (Fin n → ZMod m))
    (hf : ∀ v : stable m n, (F v : Fin n → ZMod m) = f v)
    (k : ℕ) (v : stable m n) :
    ((F ^ k) v : Fin n → ZMod m) = (f^[k]) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hf, ih, Function.iterate_succ_apply']

private theorem shiftOnStable_pow {m n : ℕ} [NeZero m] :
    shiftOnStable m n ^ n = 1 := by
  ext v : 1
  apply Subtype.ext
  rw [coe_pow_onStable _ _ coe_shiftOnStable]
  exact shift_iterate_self (v : Fin n → ZMod m)

private theorem D_onStable_pow {m n : ℕ} [NeZero m] :
    (1 + shiftOnStable m n) ^ maxPer m n = 1 := by
  ext v : 1
  apply Subtype.ext
  rw [coe_pow_onStable _ _ coe_D_onStable]
  exact v.property

private def unitOfPositivePeriod {S : Type*} [CommMonoid S] (a : S) (k : ℕ)
    (hk : 0 < k) (ha : a ^ k = 1) : Sˣ :=
  Units.mkOfMulEqOne a (a ^ (k - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hk]; exact ha)

private theorem shiftInRing {p n : ℕ} (hp : p.Prime) (k : ℕ) (hn : 0 < n)
    (hdvd : n ∣ p + 1) {A : Type*} [Ring A] [Algebra (ZMod (p ^ (k + 1))) A]
    (x : A) (hx : x ^ n = 1) (N : ℕ) (hN : 0 < N) (hu : (1 + x) ^ N = 1) :
    if k % 2 = 0 then x * (1 + x) ^ ((p - 1) * p ^ k) = 1
    else (1 + x) ^ ((p - 1) * p ^ k) = x := by
  let R := ZMod (p ^ (k + 1))
  let S := Algebra.adjoin R ({x} : Set A)
  let : CommRing S :=
    { toRing := Subalgebra.toRing S
      mul_comm := (Algebra.isMulCommutative_adjoin_singleton (R := R) x).is_comm.comm }
  let : Algebra (ZMod (p ^ (k + 1))) S := Subalgebra.algebra S
  let z : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hz : z ^ n = 1 := Subtype.ext hx
  have hd : (1 + z) ^ N = 1 := Subtype.ext hu
  let X := unitOfPositivePeriod z n hn hz
  let U := unitOfPositivePeriod (1 + z) N hN hd
  have hX : X ^ n = 1 := by
    apply Units.ext
    simpa [X, unitOfPositivePeriod] using hz
  have hcore := DucciHClosed.primePowerAlgebraShift hp k X U rfl hdvd hX
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk]
    have heq : X * (U ^ ((p - 1) * p ^ k)) = 1 := by rw [hcore, ite_eq_left hk, mul_inv_cancel]
    exact congrArg (fun a : Sˣ => ((a : S) : A)) heq
  · rw [ite_eq_right hk]
    exact congrArg (fun a : Sˣ => ((a : S) : A)) (hcore.trans (ite_eq_right hk))

theorem evenPrimePowHClosed : EvenPrimePowHClosedConj := by
  intro n p l _ hp hl hmod v hv
  by_cases hn0 : n = 0
  · subst n
    funext j
    exact Fin.elim0 j
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  let m := p ^ (k + 1)
  have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : n ∣ p + 1 := by
    have hmod' : (p : ℤ) + 1 ≡ 0 [ZMOD n] := by
      simpa using hmod.add (Int.ModEq.refl 1)
    have hdvd' := Int.modEq_zero_iff_dvd.mp hmod'
    exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hdvd')
  let H := shiftOnStable m n
  have hcore := shiftInRing hp k (Nat.pos_of_ne_zero hn0) hdvd H shiftOnStable_pow
    (maxPer m n) (maxPer_pos m n) D_onStable_pow
  have hperiod : Nat.totient (p ^ (k + 1)) = (p - 1) * p ^ k := by
    rw [Nat.totient_prime_pow_succ hp, Nat.mul_comm]
  rw [hperiod]
  let w : stable m n := ⟨v, (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv⟩
  by_cases hpar : k % 2 = 0
  · have heven : Even k := Nat.even_iff.mpr hpar
    have hsign : (-1 : ℤ) ^ (k + 1) = -1 := by simp [pow_succ, heven.neg_one_pow]
    rw [hsign]
    have heq : H * (1 + H) ^ ((p - 1) * p ^ k) = 1 := by simpa only [ite_eq_left hpar] using hcore
    have heval := congrArg (fun F : Module.End (ZMod m) (stable m n) =>
      (F w : Fin n → ZMod m)) heq
    rw [mul_apply_eq_comp, coe_shiftOnStable, coe_pow_onStable _ _ coe_D_onStable] at heval
    rw [← shiftZPow_one] at heval
    have h := congrArg (shiftZPow (-1)) heval
    rwa [shiftZPow_neg_cancel] at h
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    have hsign : (-1 : ℤ) ^ (k + 1) = 1 := by simp [pow_succ, hodd.neg_one_pow]
    rw [hsign, shiftZPow_one]
    have heq : (1 + H) ^ ((p - 1) * p ^ k) = H := by simpa only [ite_eq_right hpar] using hcore
    have heval := congrArg (fun F : Module.End (ZMod m) (stable m n) =>
      (F w : Fin n → ZMod m)) heq
    rwa [coe_pow_onStable _ _ coe_D_onStable, coe_shiftOnStable] at heval

private theorem totient_mod_four (p l : ℕ) (hp : p.Prime) (hl : 1 ≤ l)
    (hmod : (p : ℤ) ≡ -1 [ZMOD 4]) : (Nat.totient (p ^ l) : ℤ) ≡ 2 [ZMOD 4] := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have hbase : (p : ℤ) - 1 ≡ -2 [ZMOD 4] := by simpa using hmod.sub (Int.ModEq.refl 1)
  have hsign : (-1 : ℤ) ^ k * (-2) ≡ 2 [ZMOD 4] := by
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow]
      decide
    · rw [ho.neg_one_pow]
      decide
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Int.ofNat_sub hp.one_lt.le]
  exact ((hmod.pow k).mul hbase).trans hsign

private theorem iterate_mul_shift {m n a : ℕ} {β : ℤ} (v : Fin n → ZMod m)
    (hv : (map^[a]) v = shiftZPow β v) (b : ℕ) :
    (map^[a * b]) v = shiftZPow ((b : ℤ) * β) v := by
  induction b with
  | zero => simp [shiftZPow_zero]
  | succ b ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hv, map_iterate_shiftZPow, ih,
      ← shiftZPow_add, Nat.cast_succ, add_mul, one_mul, add_comm β]

private theorem cast_cycle {q m n : ℕ} [NeZero q] [NeZero m] (hd : q ∣ m)
    (v : Fin n → ZMod m) (hv : v ∈ cycleSubgroup m n) :
    castTuple hd v ∈ cycleSubgroup q n := by
  apply (mem_cycleSubgroup_iff_mem_cycle_self _).mpr
  apply (mem_cycle_self_iff_exists_pos_iterate_eq _).mpr
  refine ⟨maxPer m n, maxPer_pos m n, ?_⟩
  rw [map_iterate_castTuple, (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv]

private theorem twoPrimeComponent (p l : ℕ) (hp : p.Prime) (hl : 1 ≤ l)
    (hmod : (p : ℤ) ≡ -1 [ZMOD 4]) (b : ℕ) (hb : (b : ℤ) ≡ 2 [ZMOD 4])
    (v : Fin 4 → ZMod (p ^ l))
    (hv : v ∈ @cycleSubgroup (p ^ l) 4 ⟨pow_ne_zero l hp.ne_zero⟩) :
    (map^[Nat.totient (p ^ l) * b]) v = shiftZPow 2 v := by
  have h := evenPrimePowHClosed 4 p l (by decide) hp hl hmod v hv
  have hsign : (b : ℤ) * (-1 : ℤ) ^ l ≡ 2 [ZMOD 4] := by
    rcases Nat.even_or_odd l with he | ho
    · simpa [he.neg_one_pow] using hb
    · rw [ho.neg_one_pow]
      exact (hb.mul (Int.ModEq.refl (-1))).trans (by decide)
  exact (iterate_mul_shift v h b).trans (shiftZPow_eq_of_modEq hsign v)

theorem fourTwoPrimeWeak : FourTwoPrimeWeakConj := by
  intro p₁ p₂ l₁ l₂ hp₁ hp₂ hne _ _ hl₁ hl₂ hm₁ hm₂ v hv
  let q₁ := p₁ ^ l₁
  let q₂ := p₂ ^ l₂
  have : NeZero q₁ := ⟨pow_ne_zero _ hp₁.ne_zero⟩
  have : NeZero q₂ := ⟨pow_ne_zero _ hp₂.ne_zero⟩
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hc : q₁.Coprime q₂ := ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow _ _
  have hd₁ : q₁ ∣ q₁ * q₂ := dvd_mul_right _ _
  have hd₂ : q₂ ∣ q₁ * q₂ := dvd_mul_left _ _
  have e₁ := twoPrimeComponent p₁ l₁ hp₁ hl₁ hm₁ (Nat.totient q₂)
    (totient_mod_four p₂ l₂ hp₂ hl₂ hm₂) (castTuple hd₁ v) (cast_cycle hd₁ v hv)
  have e₂ := twoPrimeComponent p₂ l₂ hp₂ hl₂ hm₂ (Nat.totient q₁)
    (totient_mod_four p₁ l₁ hp₁ hl₁ hm₁) (castTuple hd₂ v) (cast_cycle hd₂ v hv)
  rw [map_iterate_castTuple, shiftZPow_castTuple] at e₁ e₂
  rw [Nat.mul_comm (Nat.totient q₂) (Nat.totient q₁)] at e₂
  change (map^[Nat.totient (q₁ * q₂)]) v = shiftZPow 2 v
  rw [Nat.totient_mul hc]
  let crt := ZMod.chineseRemainder hc
  have fst_crt (a : ZMod (q₁ * q₂)) : (crt a).1 = ZMod.castHom hd₁ (ZMod q₁) a := by
    have onNat (k : ℕ) :
        (crt (k : ZMod (q₁ * q₂))).1 = ZMod.castHom hd₁ (ZMod q₁) k := by
      simp only [map_natCast]
      rfl
    simpa only [ZMod.natCast_zmod_val] using onNat a.val
  have snd_crt (a : ZMod (q₁ * q₂)) : (crt a).2 = ZMod.castHom hd₂ (ZMod q₂) a := by
    have onNat (k : ℕ) :
        (crt (k : ZMod (q₁ * q₂))).2 = ZMod.castHom hd₂ (ZMod q₂) k := by
      simp only [map_natCast]
      rfl
    simpa only [ZMod.natCast_zmod_val] using onNat a.val
  funext j
  apply crt.injective
  apply Prod.ext
  · rw [fst_crt, fst_crt]
    exact congrFun e₁ j
  · rw [snd_crt, snd_crt]
    exact congrFun e₂ j

end DucciFormalPapers
