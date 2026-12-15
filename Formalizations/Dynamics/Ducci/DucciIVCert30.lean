/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVIndex
public import Formalizations.Dynamics.Ducci.DucciFourier
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.ZMod
public import Formalizations.Dynamics.Ducci.DucciRadical

/-!
# Ducci IV: a certificate at length thirty

At the prime `p = 3 394 404 961`, with `z = 1 681 516 937` of order `30` in `𝔽_p`, the one-step
shift is realised at each maximal divisor `6, 10, 15` of `30` by the exponents of the table of
returns: `(1+ξ)^{t_d} = ξ` on all roots `ξ ≠ -1` of order dividing `d`. By the spectral bridge
`DucciFourier.rel` this gives `D^{t_d} = H` on the cyclic part, so `I_6 = I_{10} = I_{15} = 1`, and
`I_3 = I_5 = 1` by divisibility of indices: the strong closure holds at all five proper divisors of
`30` of length at least `3`. The primality of `p`, the order of `z` and the four modular residues of
the second table are checked by kernel evaluation of modular powers (a fuel-bounded binary
exponentiation proved equal to `b ^ e % m`), without `native_decide`. The exclusion of every
nontrivial shift at `30` from the four residues is not formalized here.

## Main results

* `DucciIVCert30.pm_eq`: the binary modular exponentiation computes `b ^ e % m`
* `DucciIVCert30.prime_p`: `p = 3394404961` is prime
* `DucciIVCert30.isPrimitiveRoot_z`: `z` is a primitive `30`-th root of unity in `ZMod p`
* `DucciIVCert30.ret_zmod`: the return exponent gives `(1 + w)^t = w` on the `d`-th roots `w ≠ -1`
* `DucciIVCert30.rel_6`: `D^{t} = H` at `d = 6`
* `DucciIVCert30.rel_10`: `D^{t} = H` at `d = 10`
* `DucciIVCert30.rel_15`: `D^{t} = H` at `d = 15`
* `DucciIVCert30.closures`: `I_3 = I_5 = I_6 = I_{10} = I_{15} = 1` at `p`
* `DucciIVCert30.table_modulaires`: the four residues `y_s^{(p-1)/k}` of the second table

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Section "Certificates and scope", subsection "A certificate of total loss at length thirty" (tables of returns and of modular residues).
-/

@[expose] public section

namespace DucciIVCert30

/-- Binary modular exponentiation with fuel: `pm m fuel b e = b ^ e % m` when `e < 2 ^ fuel`. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else
      let r := pm m fuel (b * b % m) (e / 2)
      if e % 2 = 1 then b * r % m else r

theorem pm_eq (m : ℕ) : ∀ (fuel b e : ℕ), e < 2 ^ fuel → pm m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    simp [pm, this]
  | succ f ih =>
    intro b e he
    by_cases h0 : e = 0
    · simp [pm, h0]
    · have hlt : e / 2 < 2 ^ f := by
        have : e < 2 ^ f * 2 := by rwa [pow_succ] at he
        omega
      have h1 := ih (b * b % m) (e / 2) hlt
      have h2 : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := by
        rw [Nat.pow_mod]; conv_rhs => rw [Nat.pow_mod]
        simp
      have hb : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]
        congr 1
        omega
      simp only [pm, h0, ite_false]
      rw [h1, h2]
      split_ifs with hm
      · rw [hb, hm, pow_one, Nat.mul_mod_mod, Nat.mul_comm]
      · have : e % 2 = 0 := by omega
        rw [hb, this]; simp

/-- Primality by trial division up to a bound `K` with `n < K²`. -/
theorem prime_of_trial (n K : ℕ) (hK : n < K ^ 2) (hn : 2 ≤ n)
    (h : ∀ m < K, 2 ≤ m → n % m ≠ 0) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hn, fun m hm hms hd => ?_⟩
  have : Nat.sqrt n < K := Nat.sqrt_lt'.mpr hK
  exact h m (by omega) hm (Nat.mod_eq_zero_of_dvd hd)

/-- The prime of the certificate. -/
abbrev p : ℕ := 3394404961

/-- The element of order `30`. -/
abbrev z : ℕ := 1681516937

theorem trial_p0 : ∀ i < 10, ∀ j < 1000, 2 ≤ 1000 * (0 + i) + j →
    p % (1000 * (0 + i) + j) ≠ 0 := by
  decide +kernel

theorem trial_p1 : ∀ i < 10, ∀ j < 1000, 2 ≤ 1000 * (10 + i) + j →
    p % (1000 * (10 + i) + j) ≠ 0 := by
  decide +kernel

theorem trial_p2 : ∀ i < 10, ∀ j < 1000, 2 ≤ 1000 * (20 + i) + j →
    p % (1000 * (20 + i) + j) ≠ 0 := by
  decide +kernel

theorem trial_p3 : ∀ i < 10, ∀ j < 1000, 2 ≤ 1000 * (30 + i) + j →
    p % (1000 * (30 + i) + j) ≠ 0 := by
  decide +kernel

theorem trial_p4 : ∀ i < 10, ∀ j < 1000, 2 ≤ 1000 * (40 + i) + j →
    p % (1000 * (40 + i) + j) ≠ 0 := by
  decide +kernel

theorem trial_p5 : ∀ i < 9, ∀ j < 1000, 2 ≤ 1000 * (50 + i) + j →
    p % (1000 * (50 + i) + j) ≠ 0 := by
  decide +kernel

theorem trial_p : ∀ i < 59, ∀ j < 1000, 2 ≤ 1000 * i + j → p % (1000 * i + j) ≠ 0 := by
  intro i hi j hj h2
  have hk : i < 10 ∨ (10 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 30) ∨ (30 ≤ i ∧ i < 40) ∨
      (40 ≤ i ∧ i < 50) ∨ 50 ≤ i := by omega
  rcases hk with h | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | h1
  · have := trial_p0 i h j hj (by omega); simpa using this
  · have := trial_p1 (i - 10) (by omega) j hj (by omega)
    rwa [show 10 + (i - 10) = i by omega] at this
  · have := trial_p2 (i - 20) (by omega) j hj (by omega)
    rwa [show 20 + (i - 20) = i by omega] at this
  · have := trial_p3 (i - 30) (by omega) j hj (by omega)
    rwa [show 30 + (i - 30) = i by omega] at this
  · have := trial_p4 (i - 40) (by omega) j hj (by omega)
    rwa [show 40 + (i - 40) = i by omega] at this
  · have := trial_p5 (i - 50) (by omega) j hj (by omega)
    rwa [show 50 + (i - 50) = i by omega] at this

theorem prime_p : p.Prime := by
  refine prime_of_trial p 59000 (by norm_num) (by norm_num) ?_
  intro m hm h2
  have := trial_p (m / 1000) (by omega) (m % 1000) (Nat.mod_lt _ (by norm_num))
    (by rw [Nat.div_add_mod]; exact h2)
  rwa [Nat.div_add_mod] at this

instance : Fact p.Prime := ⟨prime_p⟩
instance : NeZero p := ⟨by norm_num⟩

/-- A modular power computed by `pm` is the power in `ZMod p`. -/
theorem cast_pow_eq (a e c : ℕ) (he : e < 2 ^ 64) (h : pm p 64 a e = c) :
    (a : ZMod p) ^ e = (c : ZMod p) := by
  rw [pm_eq p 64 a e he] at h
  rw [← h, ← Nat.cast_pow, ZMod.natCast_mod]

theorem ne_one_of_pm (a e c : ℕ) (he : e < 2 ^ 64) (h : pm p 64 a e = c) (hc : c % p ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  intro h1
  rw [cast_pow_eq a e c he h] at h1
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  apply hc
  rw [h2]
  norm_num

theorem isPrimitiveRoot_z : IsPrimitiveRoot (z : ZMod p) 30 := by
  have h30 : (z : ZMod p) ^ 30 = 1 := by
    have := cast_pow_eq z 30 1 (by norm_num) (by decide +kernel)
    simpa using this
  have hord : orderOf (z : ZMod p) = 30 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h30 ?_
    intro r hr hdvd
    have hle : r ≤ 30 := Nat.le_of_dvd (by norm_num) hdvd
    have hr' : r = 2 ∨ r = 3 ∨ r = 5 := by
      interval_cases r <;> first
        | omega
        | exact absurd hr (by norm_num)
    rcases hr' with rfl | rfl | rfl
    · exact ne_one_of_pm z 15 (p - 1) (by norm_num) (by decide +kernel) (by norm_num)
    · exact ne_one_of_pm z 10 2711852087 (by norm_num) (by decide +kernel) (by norm_num)
    · exact ne_one_of_pm z 6 3255922920 (by norm_num) (by decide +kernel) (by norm_num)
  have := IsPrimitiveRoot.orderOf (z : ZMod p)
  rwa [hord] at this

/-- The returns: at `d`, every power `ζ^i` of `ζ = z^{30/d}` has `(1 + ζ^i)^t = ζ^i`, or `1 + ζ^i = 0`. -/
def RetOK (d t : ℕ) : Prop :=
  ∀ i < d, (1 + pm p 64 z (30 / d * i)) % p = 0 ∨
    pm p 64 (1 + pm p 64 z (30 / d * i)) t = pm p 64 z (30 / d * i)

instance (d t : ℕ) : Decidable (RetOK d t) := by unfold RetOK; infer_instance

theorem retOK_6 : RetOK 6 2828670800 := by decide +kernel
theorem retOK_10 : RetOK 10 2376083472 := by decide +kernel
theorem retOK_15 : RetOK 15 1810349312 := by decide +kernel

/-- The spectral form of the return: `(1 + w)^t = w` for every `d`-th root `w ≠ -1`. -/
theorem ret_zmod (d t : ℕ) [NeZero d] (hd : d ∣ 30) (hok : RetOK d t) (ht : t < 2 ^ 64) :
    ∀ w : ZMod p, w ^ d = 1 → 1 + w ≠ 0 → (1 + w) ^ t = w := by
  intro w hw hw0
  have hd0 : d ≠ 0 := NeZero.ne d
  have h30 : 30 / d ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (by norm_num) hd) (Nat.pos_of_ne_zero hd0)
    omega
  have hζ : IsPrimitiveRoot ((z : ZMod p) ^ (30 / d)) d := by
    have := isPrimitiveRoot_z.pow_of_dvd h30 (Nat.div_dvd_of_dvd hd)
    rwa [Nat.div_div_self hd (by norm_num)] at this
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw
  have hx : ((z : ZMod p) ^ (30 / d)) ^ i = ((pm p 64 z (30 / d * i) : ℕ) : ZMod p) := by
    rw [← pow_mul]
    exact cast_pow_eq z (30 / d * i) _ (by
      have : 30 / d * i < 30 * 30 := by
        have h1 : 30 / d ≤ 30 := Nat.div_le_self _ _
        have h2 : i < 30 := lt_of_lt_of_le hi (Nat.le_of_dvd (by norm_num) hd)
        nlinarith
      exact lt_of_lt_of_le this (by norm_num)) rfl
  rcases hok i hi with h | h
  · exfalso
    apply hw0
    rw [hx]
    have : (((1 + pm p 64 z (30 / d * i) : ℕ)) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
    push_cast at this
    exact this
  · rw [hx]
    have h1 : (1 + ((pm p 64 z (30 / d * i) : ℕ) : ZMod p)) =
        ((1 + pm p 64 z (30 / d * i) : ℕ) : ZMod p) := by push_cast; rfl
    rw [h1, cast_pow_eq _ t _ ht h]

theorem rel_6 : DucciStride.Rel p 6 2828670800 1 := by
  have hζ : IsPrimitiveRoot ((z : ZMod p) ^ (30 / 6)) 6 := by
    have := isPrimitiveRoot_z.pow_of_dvd (by norm_num : 30 / 6 ≠ 0) (by norm_num : 30 / 6 ∣ 30)
    simpa using this
  refine (DucciFourier.rel (RingHom.id (ZMod p)) hζ (by norm_num) _ _).mpr ?_
  intro w hw hw0
  rw [pow_one]
  exact ret_zmod 6 _ (by norm_num) retOK_6 (by norm_num) w hw hw0

theorem rel_10 : DucciStride.Rel p 10 2376083472 1 := by
  have hζ : IsPrimitiveRoot ((z : ZMod p) ^ (30 / 10)) 10 := by
    have := isPrimitiveRoot_z.pow_of_dvd (by norm_num : 30 / 10 ≠ 0) (by norm_num : 30 / 10 ∣ 30)
    simpa using this
  refine (DucciFourier.rel (RingHom.id (ZMod p)) hζ (by norm_num) _ _).mpr ?_
  intro w hw hw0
  rw [pow_one]
  exact ret_zmod 10 _ (by norm_num) retOK_10 (by norm_num) w hw hw0

theorem rel_15 : DucciStride.Rel p 15 1810349312 1 := by
  have hζ : IsPrimitiveRoot ((z : ZMod p) ^ (30 / 15)) 15 := by
    have := isPrimitiveRoot_z.pow_of_dvd (by norm_num : 30 / 15 ≠ 0) (by norm_num : 30 / 15 ∣ 30)
    simpa using this
  refine (DucciFourier.rel (RingHom.id (ZMod p)) hζ (by norm_num) _ _).mpr ?_
  intro w hw hw0
  rw [pow_one]
  exact ret_zmod 15 _ (by norm_num) retOK_15 (by norm_num) w hw hw0

/-- A realised one-step shift gives index one. -/
theorem I_eq_one {d t : ℕ} [NeZero d] (hd : 1 < d) (ht : 0 < t) (h : DucciStride.Rel p d t 1) :
    DucciIVIndex.I p d = 1 := by
  have hmem : (⟨1, hd⟩ : Fin d) ∈ DucciRadical.B p d := ⟨t, ht, h⟩
  have := (DucciIVIndex.B_eq_multiples p d ⟨1, hd⟩).mp hmem
  exact Nat.dvd_one.mp this

/-- The strong closure at the five proper divisors of `30` of length at least `3`. -/
theorem closures :
    DucciIVIndex.I p 3 = 1 ∧ DucciIVIndex.I p 5 = 1 ∧ DucciIVIndex.I p 6 = 1 ∧
      DucciIVIndex.I p 10 = 1 ∧ DucciIVIndex.I p 15 = 1 := by
  have h6 := I_eq_one (d := 6) (by norm_num) (by norm_num) rel_6
  have h10 := I_eq_one (d := 10) (by norm_num) (by norm_num) rel_10
  have h15 := I_eq_one (d := 15) (by norm_num) (by norm_num) rel_15
  refine ⟨?_, ?_, h6, h10, h15⟩
  · have := DucciIVIndex.I_dvd_of_dvd p 6 (b := 3) (by norm_num)
    rw [h6] at this; exact Nat.dvd_one.mp this
  · have := DucciIVIndex.I_dvd_of_dvd p 10 (b := 5) (by norm_num)
    rw [h10] at this; exact Nat.dvd_one.mp this

/-- The residue `y_s = 2 + z^s + z^{-s}` modulo `p`. -/
def ys (s : ℕ) : ℕ := (2 + pm p 64 z s + pm p 64 z (30 - s)) % p

/-- The second table: the four residues `y_s`, and `y_s^{(p-1)/k}`. -/
theorem table_modulaires :
    ys 1 = 2157302214 ∧ ys 2 = 2181452342 ∧ ys 3 = 1596980899 ∧ ys 5 = 3 ∧
    pm p 64 (ys 1) ((p - 1) / 2) = 1 ∧ pm p 64 (ys 2) ((p - 1) / 4) = p - 1 ∧
    pm p 64 (ys 3) ((p - 1) / 3) = 2711852087 ∧ pm p 64 (ys 5) ((p - 1) / 5) = 3255922920 := by
  decide +kernel

/-- The binary valuation `v₂(p - 1) = 5` used to read the table. -/
theorem p_sub_one : p - 1 = 2 ^ 5 * 106075155 := by norm_num

end DucciIVCert30
