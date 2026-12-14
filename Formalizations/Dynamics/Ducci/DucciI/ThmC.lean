/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.CorK
public import Formalizations.Dynamics.Ducci.FormalPapers.TransitionGraphs

/-!
# Ducci I: D^φ(p^l) = H^((-1)^l) for n a power of two

For `n = 2^h`, an odd prime `p ≡ -1 (mod n)`, `k ≥ 0`, `l ≥ 1` and `m = 2^k p^l`, the Ducci map
satisfies `D^φ(p^l) = H^((-1)^l)` on the cyclic part of `ℤ_m^n`. The alternative formula
`D^(p-1) = H^((-1)^k)` fails for `(n, m) = (4, 9), (4, 3), (4, 12)`.

## Main results

* `DucciI.thm_C_identity`: `D^φ(p^l) = H^((-1)^l)` on `K(ℤ_m^n)` for `n = 2^h`, `m = 2^k p^l`
* `DucciI.formula_ii_false_4_9`: the formula `D^(p-1) = H^((-1)^k)` fails for `(n,m) = (4,9)`
* `DucciI.formula_ii_false_4_3`: the same formula fails for `(4,3)`
* `DucciI.formula_ii_false_4_12`: the same formula fails for `(4,12)`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

/-- Binary nilpotency in an algebra: if `x^(2^h) = 1` and the algebra is over `ℤ/2^k`, then `(1 + x)^(2^h * k) = 0`. -/
theorem nilpInRing {h k : ℕ} {A : Type*} [Ring A] [Algebra (ZMod (2 ^ k)) A]
    (x : A) (hx : x ^ (2 ^ h) = 1) : (1 + x) ^ (2 ^ h * k) = 0 := by
  let R := ZMod (2 ^ k)
  let S := Algebra.adjoin R ({x} : Set A)
  let : CommRing S :=
    { toRing := Subalgebra.toRing S
      mul_comm := (Algebra.isMulCommutative_adjoin_singleton (R := R) x).is_comm.comm }
  let : Algebra (ZMod (2 ^ k)) S := Subalgebra.algebra S
  let z : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hz : z ^ (2 ^ h) = 1 := Subtype.ext hx
  have hchar : ((2 : S)) ^ k = 0 := by
    have : ((2 : ℕ) : S) ^ k = 0 := by
      rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (2 ^ k)) S),
        ZMod.natCast_self, _root_.map_zero]
    simpa using this
  obtain ⟨w, hw⟩ := add_pow_prime_pow_dvd Nat.prime_two (1 : S) z h
  have h1 : (1 + z) ^ (2 ^ h) = 2 * (1 + w) := by
    have : (1 + z) ^ (2 ^ h) = ((1 + z) ^ (2 ^ h) - (1 ^ (2 ^ h) + z ^ (2 ^ h)))
        + (1 ^ (2 ^ h) + z ^ (2 ^ h)) := by ring
    rw [this, hw, hz]; simp; ring
  have h2 : (1 + z) ^ (2 ^ h * k) = 0 := by
    rw [pow_mul, h1, mul_pow, hchar, zero_mul]
  exact congrArg (fun a : S => (a : A)) h2

theorem nilp_tuple {h k : ℕ} (x : Fin (2 ^ h) → ZMod (2 ^ k)) :
    (map^[2 ^ h * k]) x = 0 := by
  let A := Module.End (ZMod (2 ^ k)) (Fin (2 ^ h) → ZMod (2 ^ k))
  let X : A := shiftLinear (R := ZMod (2 ^ k))
  have hXpow : ∀ j : ℕ, ∀ y, (X ^ j) y = (shift^[j]) y := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
      rfl
  have hX : X ^ (2 ^ h) = 1 := by
    ext y : 1
    rw [hXpow, shift_iterate_self]
    rfl
  have hDpow : ∀ j : ℕ, ∀ y, ((1 + X) ^ j) y = (map^[j]) y := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
      rfl
  have := nilpInRing (h := h) (k := k) X hX
  rw [← hDpow, this]
  rfl

/-- Joint injectivity of the CRT projections on tuples. -/
theorem castTuple_crt_inj {a b n : ℕ} [NeZero a] [NeZero b] (hc : Nat.Coprime a b)
    (x y : Fin n → ZMod (a * b))
    (h1 : castTuple (dvd_mul_right a b) x = castTuple (dvd_mul_right a b) y)
    (h2 : castTuple (dvd_mul_left b a) x = castTuple (dvd_mul_left b a) y) : x = y := by
  let crt := ZMod.chineseRemainder hc
  have fst_crt (c : ZMod (a * b)) : (crt c).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) c := by
    have onNat (k : ℕ) :
        (crt (k : ZMod (a * b))).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) k := by
      simp only [map_natCast]
      rfl
    simpa only [ZMod.natCast_zmod_val] using onNat c.val
  have snd_crt (c : ZMod (a * b)) : (crt c).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) c := by
    have onNat (k : ℕ) :
        (crt (k : ZMod (a * b))).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) k := by
      simp only [map_natCast]
      rfl
    simpa only [ZMod.natCast_zmod_val] using onNat c.val
  funext j
  apply crt.injective
  apply Prod.ext
  · rw [fst_crt, fst_crt]
    exact congrFun h1 j
  · rw [snd_crt, snd_crt]
    exact congrFun h2 j

theorem cast_cycle' {q m n : ℕ} [NeZero q] [NeZero m] (hd : q ∣ m)
    (v : Fin n → ZMod m) (hv : v ∈ cycleSubgroup m n) :
    castTuple hd v ∈ cycleSubgroup q n := by
  apply mem_cycleSubgroup_of_iterate_eq (maxPer_pos m n)
  rw [map_iterate_castTuple, (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv]

/-- `K(ℤ_{2^k}^{2^h}) = 0`. -/
theorem cycleSubgroup_pow_two_trivial {h k : ℕ} (w : Fin (2 ^ h) → ZMod (2 ^ k))
    (hw : w ∈ cycleSubgroup (2 ^ k) (2 ^ h)) : w = 0 := by
  have hfix : (map^[maxPer (2 ^ k) (2 ^ h)]) w = w :=
    (mem_cycleSubgroup_iff_iterate_maxPer_eq w).mp hw
  set P := maxPer (2 ^ k) (2 ^ h)
  have hP := maxPer_pos (2 ^ k) (2 ^ h)
  -- w = D^(P * (2^h * k)) w, and this is 0
  have h1 : (map^[P * (2 ^ h * k)]) w = w := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hfix _
  have h2 : (map^[P * (2 ^ h * k)]) w = 0 := by
    have hle : 2 ^ h * k ≤ P * (2 ^ h * k) := Nat.le_mul_of_pos_left _ hP
    rw [← Nat.add_sub_cancel' hle, Function.iterate_add_apply, nilp_tuple]
  rw [← h1, h2]

/-- For `n = 2^h`, `p` an odd prime with `p ≡ -1 (mod n)`, `k ≥ 0`, `l ≥ 1`, `m = 2^k p^l`: `D^φ(p^l) = H^((-1)^l)` on `K(ℤ_m^n)`. -/
theorem thm_C_identity {h k p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hl : 1 ≤ l)
    (hmod : (p : ℤ) ≡ -1 [ZMOD (2 ^ h : ℕ)]) :
    ∀ v ∈ @cycleSubgroup (2 ^ k * p ^ l) (2 ^ h)
        ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hp.ne_zero)⟩,
      (map^[Nat.totient (p ^ l)]) v = shiftZPow ((-1 : ℤ) ^ l) v := by
  intro v hv
  have h2 : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hb : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hm : NeZero (2 ^ k * p ^ l) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hc : Nat.Coprime (2 ^ k) (p ^ l) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have hd2 : 2 ^ k ∣ 2 ^ k * p ^ l := dvd_mul_right _ _
  have hd1 : p ^ l ∣ 2 ^ k * p ^ l := dvd_mul_left _ _
  have hw2 : castTuple hd2 v = 0 := cycleSubgroup_pow_two_trivial _ (cast_cycle' hd2 v hv)
  have hw1 := cast_cycle' hd1 v hv
  have key := ext_identity (n := 2 ^ h) (p := p) (f := 1) (l := l) (Nat.one_le_two_pow) hp le_rfl
    hl (by simpa using hmod) _ hw1
  have htot : Nat.totient (p ^ l) = (p ^ 1 - 1) * p ^ (l - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, Nat.mul_comm]; simp
  have hsign : (-((p : ℤ) ^ (l - 1))) ≡ (-1 : ℤ) ^ l [ZMOD (2 ^ h : ℕ)] := by
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have := (hmod.pow j).neg
    simpa [pow_succ] using this
  apply castTuple_crt_inj hc
  · rw [← map_iterate_castTuple, ← shiftZPow_castTuple, hw2, map_iterate_zero,
      shiftZPow_zero_vec]
  · rw [← map_iterate_castTuple, ← shiftZPow_castTuple, htot, key]
    exact shiftZPow_eq_of_modEq hsign _


/-- Counterexamples to the formula `D^(p-1) = H^((-1)^k)` of Lewis and Tefft: `(n,m) = (4,9)`, `(4,3)` and `(4,12)`. -/
theorem formula_ii_false_4_9 :
    ¬ ∀ v ∈ cycleSubgroup 9 4, (map^[3 - 1]) v = shiftZPow ((-1 : ℤ) ^ 0) v := by
  intro h
  have hv : (![0, 1, 2, 1] : Fin 4 → ZMod 9) ∈ cycleSubgroup 9 4 :=
    mem_cycleSubgroup_of_iterate_eq (k := 24) (by norm_num) (by decide)
  have := h _ hv
  rw [pow_zero, shiftZPow_one] at this
  revert this
  decide

theorem formula_ii_false_4_3 :
    ¬ ∀ v ∈ cycleSubgroup 3 4, (map^[3 - 1]) v = shiftZPow ((-1 : ℤ) ^ 0) v := by
  intro h
  have hv : (![1, 1, 0, 0] : Fin 4 → ZMod 3) ∈ cycleSubgroup 3 4 :=
    mem_cycleSubgroup_of_iterate_eq (k := 8) (by norm_num) (by decide)
  have := h _ hv
  rw [pow_zero, shiftZPow_one] at this
  revert this
  decide

theorem formula_ii_false_4_12 :
    ¬ ∀ v ∈ cycleSubgroup 12 4, (map^[3 - 1]) v = shiftZPow ((-1 : ℤ) ^ 2) v := by
  intro h
  have hv : (![4, 4, 0, 0] : Fin 4 → ZMod 12) ∈ cycleSubgroup 12 4 :=
    mem_cycleSubgroup_of_iterate_eq (k := 8) (by norm_num) (by decide)
  have := h _ hv
  rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num, shiftZPow_one] at this
  revert this
  decide

end DucciI
