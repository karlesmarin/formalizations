/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIII
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Ducci III: the maximum rule for the 2-adic exponent at an odd composite modulus

For an odd modulus `M` and length `2 ^ a` with `a ≥ 2`, let `W = D ^ 2 H⁻¹` on the periodic part and
`T(M)` the 2-adic valuation of its order. The valuation at `M` is the maximum of the local
valuations at the prime factors of `M`. The exceptional case of the size formula holds at `M`
exactly when `T(M) > 0` and every prime factor is exceptional with local valuation equal to `T(M)`.
The number of realised shifts at `M` is then a power of two given by the size formula with exponent
`T(M)`. Even moduli (the `2 ^ d` part) are not formalized here.

## Main results

* `V449.ducci3_modmax_T`: for odd `M` and length `2 ^ a`, `T M = max_p T p` over the prime factors
* `V449.ducci3_modmax_exc`: the exceptional case at `M` is equivalent to the global exception
* `V449.ducci3_modmax`: the number of realised shifts at `M` is the power of two given by the size formula

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Lemma `lem:modmax`.
-/

@[expose] public section

open Papers.arxiv_2502_03345 DucciReversal
open scoped Classical

noncomputable section
namespace V449

/-- `W = D^2 H^{-1}` on the periodic part of `(ZMod m)^n`. -/
def W (m n : ℕ) [NeZero m] : Equiv.Perm (cycleSubgroup m n) := D m n ^ 2 * (H m n)⁻¹

/-- `T(m) = v_2(ord W)`. -/
def T (m n : ℕ) [NeZero m] : ℕ := (orderOf (W m n)).factorization 2

/-- The exceptional case of the size formula: `w` even and `W^(w/2) = H^(n/2)`. -/
def Exc (m n : ℕ) [NeZero m] : Prop :=
  Even (orderOf (W m n)) ∧ W m n ^ (orderOf (W m n) / 2) = H m n ^ (n / 2)

/-- `T` at a prime factor (junk value `0` at `0`). -/
def Tp (p n : ℕ) : ℕ := if h : p = 0 then 0 else haveI : NeZero p := ⟨h⟩; T p n

/-- `Exc` at a prime factor. -/
def Excp (p n : ℕ) : Prop := ∃ h : p ≠ 0, haveI : NeZero p := ⟨h⟩; Exc p n

/-- `T(M) = max` of the local values over the prime factors (`0` if there are none). -/
def Tmax (M n : ℕ) : ℕ := M.primeFactors.sup fun p => Tp p n

/-- Global exception: `T(M) > 0` and every prime factor is exceptional with `T(p) = T(M)`. -/
def ExcAll (M n : ℕ) : Prop := 0 < Tmax M n ∧ ∀ p ∈ M.primeFactors, Tp p n = Tmax M n ∧ Excp p n

theorem ducci3_aux_rel_lift {M n a b : ℕ} [NeZero M]
    (h : ∀ p ∈ M.primeFactors, ∀ [NeZero p], DucciStride.Rel p n a b) :
    DucciStride.Rel M n (M * a) (M * b) := by
  apply DucciRecombine.combine
  intro p hp inst
  have pp := Nat.prime_of_mem_primeFactors hp
  let : NeZero p := ⟨pp.ne_zero⟩
  let k := M.factorization p - 1
  have hk : M.factorization p = k + 1 := by
    have := pp.factorization_pos_of_dvd (NeZero.ne M) (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hd : p ^ k ∣ M :=
    (pow_dvd_pow p (Nat.sub_le _ _)).trans (Nat.ordProj_dvd M p)
  obtain ⟨z, hz⟩ := hd
  have hh := DucciLocalLift.scale z (DucciLocalLift.lift k (h p hp))
  have hea : z * (p ^ k * a) = M * a := by rw [hz]; ring
  have heb : z * (p ^ k * b) = M * b := by rw [hz]; ring
  rw [hea, heb, ← hk] at hh
  exact hh

theorem ducci3_aux_W_rel {m n k s : ℕ} [NeZero m] :
    W m n ^ k = H m n ^ s ↔ DucciStride.Rel m n (2 * k) (s + k) := by
  rw [DucciReturn.rel_iff]
  unfold W
  rw [((DucciReversal.commute.pow_left 2).inv_right).mul_pow,
    inv_pow, ← pow_mul, mul_inv_eq_iff_eq_mul, ← pow_add]

theorem ducci3_aux_W_down {m q n k s : ℕ} [NeZero m] [NeZero q]
    (hd : q ∣ m) (h : W m n ^ k = H m n ^ s) :
    W q n ^ k = H q n ^ s :=
  ducci3_aux_W_rel.mpr (DucciReduce.down hd (ducci3_aux_W_rel.mp h))

theorem ducci3_aux_W_lift {M n k s : ℕ} [NeZero M]
    (h : ∀ p ∈ M.primeFactors, ∀ [NeZero p], W p n ^ k = H p n ^ s) :
    W M n ^ (M * k) = H M n ^ (M * s) := by
  apply ducci3_aux_W_rel.mpr
  have hh := ducci3_aux_rel_lift (fun p hp _ => ducci3_aux_W_rel.mp (h p hp))
  convert hh using 1 <;> ring

def ducci3_aux_word (p n : ℕ) : ℕ :=
  if h : p = 0 then 1 else haveI : NeZero p := ⟨h⟩; orderOf (W p n)

theorem ducci3_aux_word_eq (p n : ℕ) [NeZero p] :
    ducci3_aux_word p n = orderOf (W p n) := by
  simp [ducci3_aux_word, NeZero.ne p]

theorem ducci3_aux_word_ne_zero (p n : ℕ) : ducci3_aux_word p n ≠ 0 := by
  by_cases hp : p = 0
  · simp [ducci3_aux_word, hp]
  · let : NeZero p := ⟨hp⟩
    rw [ducci3_aux_word_eq]
    exact (orderOf_pos _).ne'

theorem ducci3_aux_word_dvd {M p n : ℕ} [NeZero M] [NeZero p] (hp : p ∣ M) :
    orderOf (W p n) ∣ orderOf (W M n) := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using ducci3_aux_W_down (n := n) (s := 0) hp
    (by simp)

theorem ducci3_aux_T_modmax {M n : ℕ} (hM : Odd M) [NeZero M] :
    T M n = Tmax M n := by
  let L := M.primeFactors.lcm (fun p => ducci3_aux_word p n)
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr
    (fun p _ => ducci3_aux_word_ne_zero p n)
  have hw : orderOf (W M n) ≠ 0 := (orderOf_pos _).ne'
  have hlow : L ∣ orderOf (W M n) := by
    apply Finset.lcm_dvd
    intro p hp
    let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    rw [ducci3_aux_word_eq]
    exact ducci3_aux_word_dvd (Nat.dvd_of_mem_primeFactors hp)
  have hupp : orderOf (W M n) ∣ M * L := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have hh := ducci3_aux_W_lift (M := M) (n := n) (k := L) (s := 0) (by
      intro p hp inst
      rw [pow_zero, ← orderOf_dvd_iff_pow_eq_one, ← ducci3_aux_word_eq]
      exact Finset.dvd_lcm hp)
    simpa using hh
  have hM2 : M.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := hM
      omega)
  have hlo := (Nat.factorization_le_iff_dvd hL hw).mpr hlow 2
  have hhi := (Nat.factorization_le_iff_dvd hw (mul_ne_zero (NeZero.ne M) hL)).mpr hupp 2
  rw [Nat.factorization_mul (NeZero.ne M) hL, Finsupp.add_apply, hM2, zero_add] at hhi
  have he : T M n = L.factorization 2 := le_antisymm hhi hlo
  rw [he]
  dsimp only [L, Tmax]
  rw [Finset.factorization_lcm (fun p _ => ducci3_aux_word_ne_zero p n)]
  apply Finset.sup_congr rfl
  intro p hp
  have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  let : NeZero p := ⟨hp0⟩
  simp [ducci3_aux_word_eq, Tp, hp0, T]

theorem ducci3_modmax_T {a M : ℕ} (ha : 2 ≤ a) (hM : Odd M) [NeZero M] :
    T M (2 ^ a) = Tmax M (2 ^ a) := by
  have _ha := ha
  exact ducci3_aux_T_modmax hM

theorem ducci3_aux_half_one {G : Type*} [Monoid G] {x : G} {w : ℕ}
    (hw : w ≠ 0) (he : Even w) (hx : orderOf x ∣ w) :
    x ^ (w / 2) = 1 ↔ (orderOf x).factorization 2 < w.factorization 2 := by
  have hx0 := ne_zero_of_dvd_ne_zero hw hx
  obtain ⟨d, hd⟩ := hx
  have hd0 : d ≠ 0 := by intro h; rw [h, mul_zero] at hd; exact hw hd
  rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd (even_iff_two_dvd.mp he),
    Nat.mul_comm 2, hd, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hx0),
    Nat.factorization_mul hx0 hd0, Finsupp.add_apply,
    Nat.prime_two.dvd_iff_one_le_factorization hd0]
  omega

theorem ducci3_aux_half_eq {G : Type*} [Monoid G] {x : G} {w : ℕ}
    (hw : w ≠ 0) (he : Even w) (hx : orderOf x ∣ w)
    (hv : (orderOf x).factorization 2 = w.factorization 2) :
    x ^ (w / 2) = x ^ (orderOf x / 2) := by
  have hx0 := ne_zero_of_dvd_ne_zero hw hx
  obtain ⟨k, hk⟩ := hx
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact hw hk
  have hkv : k.factorization 2 = 0 := by
    rw [hk, Nat.factorization_mul hx0 hk0, Finsupp.add_apply] at hv
    omega
  have hko : Odd k := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd,
      Nat.prime_two.dvd_iff_one_le_factorization hk0, hkv]
    omega
  have hxe : Even (orderOf x) := by
    apply even_iff_two_dvd.mpr
    apply (Nat.prime_two.dvd_iff_one_le_factorization hx0).mpr
    rw [hv]
    exact (Nat.prime_two.dvd_iff_one_le_factorization hw).mp (even_iff_two_dvd.mp he)
  have hhalf : w / 2 = orderOf x / 2 * k := by
    calc
      w / 2 = (k * orderOf x) / 2 := by rw [hk, Nat.mul_comm k]
      _ = k * (orderOf x / 2) := Nat.mul_div_assoc k hxe.two_dvd
      _ = orderOf x / 2 * k := Nat.mul_comm _ _
  have hs : (x ^ (orderOf x / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hxe.two_dvd, pow_orderOf_eq_one]
  rw [hhalf, pow_mul, pow_eq_pow_mod k hs, Nat.odd_iff.mp hko, pow_one]

theorem ducci3_aux_H_pow (m n : ℕ) [NeZero m] : H m n ^ n = 1 := by
  ext x : 1
  exact Subtype.ext ((H_pow x n).trans (shift_iterate_self x.val))

theorem ducci3_aux_odd_pow {G : Type*} [Monoid G] {x : G} {m : ℕ}
    (hx : x ^ 2 = 1) (hm : Odd m) : x ^ m = x := by
  obtain ⟨k, hk⟩ := hm
  rw [hk, pow_add, pow_mul, hx, one_pow, pow_one, one_mul]

theorem ducci3_aux_Exc_local {M n : ℕ} [NeZero M] (hM : Odd M) (hn : Even n) :
    Exc M n ↔ Even (orderOf (W M n)) ∧
      ∀ p ∈ M.primeFactors, ∀ [NeZero p],
        W p n ^ (orderOf (W M n) / 2) = H p n ^ (n / 2) := by
  constructor
  · intro h
    refine ⟨h.1, fun p hp _ => ?_⟩
    exact ducci3_aux_W_down (Nat.dvd_of_mem_primeFactors hp) h.2
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    have hW : (W M n ^ (orderOf (W M n) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel he.two_dvd, pow_orderOf_eq_one]
    have hH : (H M n ^ (n / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hn.two_dvd, ducci3_aux_H_pow]
    have hh := ducci3_aux_W_lift h
    rw [Nat.mul_comm M (orderOf (W M n) / 2), Nat.mul_comm M (n / 2),
      pow_mul, pow_mul, ducci3_aux_odd_pow hW hM, ducci3_aux_odd_pow hH hM] at hh
    exact hh

theorem ducci3_modmax_exc {a M : ℕ} (ha : 2 ≤ a) (hM : Odd M) [NeZero M] :
    Exc M (2 ^ a) ↔ ExcAll M (2 ^ a) := by
  have hn : 3 ≤ 2 ^ a := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    norm_num at this
    omega
  have hen : Even (2 ^ a) := (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  have hw : orderOf (W M (2 ^ a)) ≠ 0 := (orderOf_pos _).ne'
  have hT := ducci3_modmax_T ha hM
  have hEv : Even (orderOf (W M (2 ^ a))) ↔ 0 < Tmax M (2 ^ a) := by
    rw [even_iff_two_dvd, Nat.prime_two.dvd_iff_one_le_factorization hw]
    change 1 ≤ T M (2 ^ a) ↔ 0 < Tmax M (2 ^ a)
    rw [hT]
    omega
  rw [ducci3_aux_Exc_local hM hen]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨hEv.mp he, ?_⟩
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨pp⟩
    have hd := ducci3_aux_word_dvd (n := 2 ^ a) (Nat.dvd_of_mem_primeFactors hp)
    have hpw : orderOf (W p (2 ^ a)) ≠ 0 := (orderOf_pos _).ne'
    have hcop : Nat.Coprime p (2 ^ a) :=
      (hM.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).coprime_two_right.pow_right a
    have hfull := DucciPrimeOrder.full_coprime hn hcop
    have hH : H p (2 ^ a) ^ (2 ^ a / 2) ≠ 1 := by
      intro hh
      have hd' : 2 ^ a ∣ 2 ^ a / 2 := by
        simpa only [hfull] using orderOf_dvd_iff_pow_eq_one.mpr hh
      have := Nat.le_of_dvd (by omega : 0 < 2 ^ a / 2) hd'
      omega
    have hnot : W p (2 ^ a) ^ (orderOf (W M (2 ^ a)) / 2) ≠ 1 := by
      rw [h p hp]
      exact hH
    have hv : (orderOf (W p (2 ^ a))).factorization 2 =
        (orderOf (W M (2 ^ a))).factorization 2 := by
      have hle := (Nat.factorization_le_iff_dvd hpw hw).mpr hd 2
      have hlt := mt (ducci3_aux_half_one hw he hd).mpr hnot
      omega
    have hpe : Even (orderOf (W p (2 ^ a))) := by
      rw [even_iff_two_dvd, Nat.prime_two.dvd_iff_one_le_factorization hpw, hv]
      exact (Nat.prime_two.dvd_iff_one_le_factorization hw).mp he.two_dvd
    refine ⟨?_, pp.ne_zero, hpe, ?_⟩
    · simpa only [Tp, pp.ne_zero, ↓reduceDIte, ← hT, T] using hv
    · exact (ducci3_aux_half_eq hw he hd hv).symm.trans (h p hp)
  · rintro ⟨ht, h⟩
    have he := hEv.mpr ht
    refine ⟨he, ?_⟩
    intro p hp inst
    obtain ⟨hv, hp0, hep⟩ := h p hp
    have hd := ducci3_aux_word_dvd (n := 2 ^ a) (Nat.dvd_of_mem_primeFactors hp)
    have hv' : (orderOf (W p (2 ^ a))).factorization 2 =
        (orderOf (W M (2 ^ a))).factorization 2 := by
      simpa only [Tp, hp0, ↓reduceDIte, ← hT, T] using hv
    exact (ducci3_aux_half_eq hw he hd hv').trans hep.2

theorem ducci3_aux_H_full {a M : ℕ} (ha : 2 ≤ a) (hM : Odd M)
    [NeZero M] (hM1 : M ≠ 1) : orderOf (H M (2 ^ a)) = 2 ^ a := by
  have hn : 3 ≤ 2 ^ a := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    norm_num at this
    omega
  obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd hM1
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime p (2 ^ a) :=
    (hM.of_dvd_nat hpM).coprime_two_right.pow_right a
  have hl := DucciPrimeOrder.full_coprime hn hcop
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr (ducci3_aux_H_pow M (2 ^ a))
  · have hh : DucciStride.Rel M (2 ^ a) 0 (orderOf (H M (2 ^ a))) := by
      rw [DucciReturn.rel_iff, pow_zero, pow_orderOf_eq_one]
    have hd := DucciReduce.down hpM hh
    rw [DucciReturn.rel_iff, pow_zero] at hd
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hd.symm
    simpa only [hl] using hdiv

theorem ducci3_aux_even_card {m n : ℕ} [NeZero m] [NeZero n]
    (ho : orderOf (H m n) = n) (he : Even n) :
    (DucciRadical.B m n).ncard =
      n / Nat.gcd n (if Exc m n then (orderOf (W m n) + n) / 2 else orderOf (W m n)) := by
  have hf := DucciReturn.even m n (by rw [ho]; exact he)
  rw [ho] at hf
  unfold Exc W
  dsimp only at hf
  split_ifs at hf ⊢ <;> exact DucciFullOrder.card hf ho

theorem ducci3_aux_dyadic_size {a M : ℕ} (ha : 2 ≤ a) (hM : Odd M)
    [NeZero M] (hM1 : M ≠ 1) :
    (DucciRadical.B M (2 ^ a)).ncard =
      2 ^ (if Exc M (2 ^ a) then
        (if T M (2 ^ a) = a then 0 else a - min a (T M (2 ^ a)) + 1)
        else a - T M (2 ^ a)) := by
  have hn : 2 ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have : NeZero (2 ^ a) := ⟨hn⟩
  have he : Even (2 ^ a) := (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  have hw : orderOf (W M (2 ^ a)) ≠ 0 := (orderOf_pos _).ne'
  have hf := ducci3_aux_even_card (ducci3_aux_H_full ha hM hM1) he
  have hd : (DucciRadical.B M (2 ^ a)).ncard ∣ 2 ^ a := by
    rw [hf]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hv : (DucciRadical.B M (2 ^ a)).ncard.factorization 2 =
      (if Exc M (2 ^ a) then
        (if T M (2 ^ a) = a then 0 else a - min a (T M (2 ^ a)) + 1)
        else a - T M (2 ^ a)) := by
    rw [hf]
    by_cases h : Exc M (2 ^ a)
    · rw [ite_eq_left h, ite_eq_left h]
      dsimp only [T]
      have hs := DucciIIIDyadic.special hn hw he h.1
      by_cases ht : (orderOf (W M (2 ^ a))).factorization 2 = a
      · simpa only [Nat.factorization_pow_self Nat.prime_two, ht, ite_true] using hs
      · simpa only [Nat.factorization_pow_self Nat.prime_two, ht, ite_false] using hs
    · rw [ite_eq_right h, ite_eq_right h]
      simpa only [T, Nat.factorization_pow_self Nat.prime_two] using
        DucciIIIDyadic.ordinary hn hw
  rw [← hv]
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [hk, Nat.factorization_pow_self Nat.prime_two]

theorem ducci3_modmax {a M : ℕ} (ha : 2 ≤ a) (hM : Odd M) [NeZero M] :
    (DucciRadical.B M (2 ^ a)).ncard =
      2 ^ (if ExcAll M (2 ^ a) then (if Tmax M (2 ^ a) = a then 0 else a - min a (Tmax M (2 ^ a)) + 1)
           else a - Tmax M (2 ^ a)) := by
  by_cases hM1 : M = 1
  · subst M
    have hb : DucciRadical.B 1 (2 ^ a) = Set.univ := by
      ext j
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨1, by decide, fun x => Subsingleton.elim _ _⟩
    simp [hb, ExcAll, Tmax]
  · rw [ducci3_aux_dyadic_size ha hM hM1, ducci3_modmax_exc ha hM,
      ducci3_modmax_T ha hM]

end V449
