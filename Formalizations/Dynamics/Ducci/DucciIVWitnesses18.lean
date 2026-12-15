/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVCert30

/-!
# Ducci IV: two witnesses at length eighteen

For `p = 24 412 249` and `p = 149 662 153`, both `≡ 1 (mod 18)`, the closures `I₃ = I₆ = I₉ = 1`
hold by explicit return exponents checked on all roots through `DucciFourier.rel`, and the index at
`18` is `6` (so `|B(18,p)| = 3`) for the first prime and `2` (so `|B(18,p)| = 9`) for the second. A
shift is excluded by a relation `∏ (1+w_i)^{u_i} = 1` between the values together with
`(∏ w_i^{u_i})^b ≠ 1`. Primality, orders and relations are checked by kernel evaluation of
fuel-bounded modular powers, without `native_decide`. The other two witnesses of the table (primes
`5` and `4513` in extension fields) are not formalized here.

## Main results

* `DucciIVWitnesses18.rel_of_pm`: a return exponent checked on the powers of `z` gives `D^t = H^b`
* `DucciIVWitnesses18.not_rel`: a relation between the values excludes the shift `b`
* `DucciIVWitnesses18.closures_24412249`: `I₃ = I₆ = I₉ = 1` and `I₁₈ = 6` at `p = 24412249`
* `DucciIVWitnesses18.closures_149662153`: `I₃ = I₆ = I₉ = 1` and `I₁₈ = 2` at `p = 149662153`

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Subsection "Four witnesses at length eighteen", Table the table of witnesses (the two witnesses with prime field residues).
-/

@[expose] public section

namespace DucciIVWitnesses18

open DucciIVCert30 (pm pm_eq prime_of_trial)

section generic

variable (p : ℕ)

theorem pm_lt (hp : 1 < p) (a e : ℕ) (he : e < 2 ^ 64) : pm p 64 a e < p := by
  rw [pm_eq p 64 a e he]; exact Nat.mod_lt _ (by omega)

theorem cast_pow (a e : ℕ) (he : e < 2 ^ 64) :
    (a : ZMod p) ^ e = ((pm p 64 a e : ℕ) : ZMod p) := by
  rw [pm_eq p 64 a e he, ← Nat.cast_pow, ZMod.natCast_mod]

theorem cast_eq_iff (_hp : 1 < p){c d : ℕ} (hc : c < p) (hd : d < p) :
    (c : ZMod p) = (d : ZMod p) ↔ c = d := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]

theorem pow_ne_one_of_pm (hp : 1 < p) (a e : ℕ) (he : e < 2 ^ 64) (h : pm p 64 a e ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  rw [cast_pow p a e he]
  intro h1
  have h2 : ((pm p 64 a e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
  exact h ((cast_eq_iff p hp (pm_lt p hp a e he) hp).mp h2)

theorem isPrimitiveRoot_18 [Fact p.Prime] (z : ℕ) (h18 : pm p 64 z 18 = 1) (h9 : pm p 64 z 9 ≠ 1)
    (h6 : pm p 64 z 6 ≠ 1) : IsPrimitiveRoot (z : ZMod p) 18 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h18' : (z : ZMod p) ^ 18 = 1 := by
    rw [cast_pow p z 18 (by norm_num), h18]; simp
  have hord : orderOf (z : ZMod p) = 18 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h18' ?_
    intro r hr hdvd
    have hle : r ≤ 18 := Nat.le_of_dvd (by norm_num) hdvd
    have hr' : r = 2 ∨ r = 3 := by
      interval_cases r <;> first
        | omega
        | exact absurd hr (by norm_num)
    rcases hr' with rfl | rfl
    · exact pow_ne_one_of_pm p hp z 9 (by norm_num) h9
    · exact pow_ne_one_of_pm p hp z 6 (by norm_num) h6
  have := IsPrimitiveRoot.orderOf (z : ZMod p)
  rwa [hord] at this

/-- The return of exponent `t` on `d`-th roots, checked on the powers of `z`. -/
def OK (z d t b : ℕ) : Prop :=
  ∀ i < d, (1 + pm p 64 z (18 / d * i)) % p = 0 ∨
    pm p 64 (1 + pm p 64 z (18 / d * i)) t = pm p 64 (pm p 64 z (18 / d * i)) b

instance (z d t b : ℕ) : Decidable (OK p z d t b) := by unfold OK; infer_instance

/-- A return exponent checked on all the roots gives `D^t = H^b` on the cyclic part. -/
theorem rel_of_pm [Fact p.Prime] (z : ℕ) (hz : IsPrimitiveRoot (z : ZMod p) 18) (d t b : ℕ)
    [NeZero d] (hd : d ∣ 18) (hcop : Nat.Coprime p d) (ht : t < 2 ^ 64) (hb : b < 2 ^ 64)
    (hok : OK p z d t b) : DucciStride.Rel p d t b := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hd0 : d ≠ 0 := NeZero.ne d
  have h18 : 18 / d ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (by norm_num) hd) (Nat.pos_of_ne_zero hd0)
    omega
  have hζ : IsPrimitiveRoot ((z : ZMod p) ^ (18 / d)) d := by
    have := hz.pow_of_dvd h18 (Nat.div_dvd_of_dvd hd)
    rwa [Nat.div_div_self hd (by norm_num)] at this
  refine (DucciFourier.rel (RingHom.id (ZMod p)) hζ hcop t b).mpr ?_
  intro w hw hw0
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw
  have hdle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hd
  have hidx : 18 / d * i < 2 ^ 64 := by
    have h1 : 18 / d ≤ 18 := Nat.div_le_self _ _
    have : 18 / d * i < 18 * 18 := by nlinarith
    exact lt_of_lt_of_le this (by norm_num)
  have hx : ((z : ZMod p) ^ (18 / d)) ^ i = ((pm p 64 z (18 / d * i) : ℕ) : ZMod p) := by
    rw [← pow_mul]; exact cast_pow p z _ hidx
  have hxlt := pm_lt p hp z (18 / d * i) hidx
  rcases hok i hi with h | h
  · exfalso
    apply hw0
    rw [hx]
    have : (((1 + pm p 64 z (18 / d * i) : ℕ)) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
    push_cast at this
    exact this
  · rw [hx]
    have h1 : (1 + ((pm p 64 z (18 / d * i) : ℕ) : ZMod p)) =
        ((1 + pm p 64 z (18 / d * i) : ℕ) : ZMod p) := by push_cast; rfl
    rw [h1, cast_pow p _ t ht, cast_pow p _ b hb, h]

/-- A relation between the values excludes the shift `b`: if `∏ (1 + w_i)^{u_i} = 1` while
`(∏ w_i^{u_i})^b ≠ 1`, no exponent `a` satisfies `(1 + w_i)^a = w_i^b` for `i = 1, 2`. -/
theorem not_rel [Fact p.Prime] (z : ℕ) (hz : IsPrimitiveRoot (z : ZMod p) 18) (hcop : Nat.Coprime p 18)
    (b i1 i2 u1 u2 : ℕ) (hb : b < 2 ^ 64) (hu1 : u1 < 2 ^ 64) (hu2 : u2 < 2 ^ 64)
    (hi1 : i1 < 18) (hi2 : i2 < 18)
    (hne1 : (1 + pm p 64 z i1) % p ≠ 0) (hne2 : (1 + pm p 64 z i2) % p ≠ 0)
    (hprod : (pm p 64 (1 + pm p 64 z i1) u1 * pm p 64 (1 + pm p 64 z i2) u2) % p = 1)
    (hno : pm p 64 ((pm p 64 (pm p 64 z i1) u1 * pm p 64 (pm p 64 z i2) u2) % p) b ≠ 1) :
    ∀ a, ¬ DucciStride.Rel p 18 a b := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  intro a hrel
  have hspec := (DucciFourier.rel (RingHom.id (ZMod p)) hz hcop a b).mp hrel
  have hb18 : ∀ i : ℕ, i < 18 → i < 2 ^ 64 := fun i hi => lt_of_lt_of_le hi (by norm_num)
  -- the roots
  have hw : ∀ i : ℕ, ((z : ZMod p) ^ i) ^ 18 = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hxi : ∀ i, i < 18 → (z : ZMod p) ^ i = ((pm p 64 z i : ℕ) : ZMod p) :=
    fun i hi => cast_pow p z i (hb18 i hi)
  have hne : ∀ i, i < 18 → (1 + pm p 64 z i) % p ≠ 0 → 1 + (z : ZMod p) ^ i ≠ 0 := by
    intro i hi h h0
    apply h
    rw [hxi i hi] at h0
    have : (((1 + pm p 64 z i : ℕ)) : ZMod p) = 0 := by push_cast; exact h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact Nat.mod_eq_zero_of_dvd this
  have e1 := hspec _ (hw i1) (hne i1 hi1 hne1)
  have e2 := hspec _ (hw i2) (hne i2 hi2 hne2)
  -- the product of the values is one
  have hP : ((1 + (z : ZMod p) ^ i1) ^ u1 * (1 + (z : ZMod p) ^ i2) ^ u2) = 1 := by
    rw [hxi i1 hi1, hxi i2 hi2]
    have h1 : (1 + ((pm p 64 z i1 : ℕ) : ZMod p)) = ((1 + pm p 64 z i1 : ℕ) : ZMod p) := by
      push_cast; rfl
    have h2 : (1 + ((pm p 64 z i2 : ℕ) : ZMod p)) = ((1 + pm p 64 z i2 : ℕ) : ZMod p) := by
      push_cast; rfl
    rw [h1, h2, cast_pow p _ u1 hu1, cast_pow p _ u2 hu2, ← Nat.cast_mul, ← ZMod.natCast_mod, hprod]
    simp
  -- raise to the power `a`
  have hlhs : (((1 + (z : ZMod p) ^ i1) ^ u1 * (1 + (z : ZMod p) ^ i2) ^ u2)) ^ a =
      (((z : ZMod p) ^ i1) ^ u1 * ((z : ZMod p) ^ i2) ^ u2) ^ b := by
    calc (((1 + (z : ZMod p) ^ i1) ^ u1 * (1 + (z : ZMod p) ^ i2) ^ u2)) ^ a
        = (((1 + (z : ZMod p) ^ i1) ^ a) ^ u1 * ((1 + (z : ZMod p) ^ i2) ^ a) ^ u2) := by ring
      _ = ((((z : ZMod p) ^ i1) ^ b) ^ u1 * (((z : ZMod p) ^ i2) ^ b) ^ u2) := by rw [e1, e2]
      _ = (((z : ZMod p) ^ i1) ^ u1 * ((z : ZMod p) ^ i2) ^ u2) ^ b := by ring
  rw [hP, one_pow] at hlhs
  apply hno
  have hY : ((z : ZMod p) ^ i1) ^ u1 * ((z : ZMod p) ^ i2) ^ u2 =
      (((pm p 64 (pm p 64 z i1) u1 * pm p 64 (pm p 64 z i2) u2) % p : ℕ) : ZMod p) := by
    rw [hxi i1 hi1, hxi i2 hi2, cast_pow p _ u1 hu1, cast_pow p _ u2 hu2, ← Nat.cast_mul,
      ← ZMod.natCast_mod]
  rw [hY, cast_pow p _ b hb] at hlhs
  have hlt := pm_lt p hp ((pm p 64 (pm p 64 z i1) u1 * pm p 64 (pm p 64 z i2) u2) % p) b hb
  exact (cast_eq_iff p hp hlt hp).mp (by simpa using hlhs.symm)

/-- Primality by trial division in `13` chunks of `1000` (kernel evaluation). -/
theorem prime_chunks (n : ℕ) (hK : n < 13000 ^ 2) (hn : 2 ≤ n)
    (h : ∀ i < 13, ∀ j < 1000, 2 ≤ 1000 * i + j → n % (1000 * i + j) ≠ 0) : n.Prime := by
  refine prime_of_trial n 13000 hK hn ?_
  intro m hm h2
  have := h (m / 1000) (by omega) (m % 1000) (Nat.mod_lt _ (by norm_num))
    (by rwa [Nat.div_add_mod])
  rwa [Nat.div_add_mod] at this

/-- A realised one-step shift gives index one. -/
theorem I_eq_one_of_rel (p : ℕ) [NeZero p] {d t : ℕ} [NeZero d] (hd : 1 < d) (ht : 0 < t)
    (h : DucciStride.Rel p d t 1) : DucciIVIndex.I p d = 1 := by
  have hmem : (⟨1, hd⟩ : Fin d) ∈ DucciRadical.B p d := ⟨t, ht, h⟩
  exact Nat.dvd_one.mp ((DucciIVIndex.B_eq_multiples p d ⟨1, hd⟩).mp hmem)

end generic

/-! ### The prime `24 412 249` -/

section P1

abbrev p1 : ℕ := 24412249
abbrev z1 : ℕ := 23948618

theorem prime_p1 : p1.Prime :=
  prime_chunks p1 (by norm_num) (by norm_num) (by decide +kernel)

instance : Fact p1.Prime := ⟨prime_p1⟩
instance : NeZero p1 := ⟨by norm_num⟩

theorem z1_prim : IsPrimitiveRoot (z1 : ZMod p1) 18 :=
  isPrimitiveRoot_18 p1 z1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rel1_6 : DucciStride.Rel p1 6 1356236 1 :=
  rel_of_pm p1 z1 z1_prim 6 _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem rel1_9 : DucciStride.Rel p1 9 21699776 1 :=
  rel_of_pm p1 z1 z1_prim 9 _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem rel1_18 : DucciStride.Rel p1 18 8137416 6 :=
  rel_of_pm p1 z1 z1_prim 18 _ 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem no1_1 : ∀ a, ¬ DucciStride.Rel p1 18 a 1 :=
  not_rel p1 z1 z1_prim (by norm_num) 1 1 1 3051531 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem no1_2 : ∀ a, ¬ DucciStride.Rel p1 18 a 2 :=
  not_rel p1 z1 z1_prim (by norm_num) 2 1 2 2576771 8010872 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem no1_3 : ∀ a, ¬ DucciStride.Rel p1 18 a 3 :=
  not_rel p1 z1 z1_prim (by norm_num) 3 1 1 3051531 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- At `p = 24412249`: `I₃ = I₆ = I₉ = 1` and `I₁₈ = 6`, so `|B(18,p)| = 3`. -/
theorem closures_24412249 :
    DucciIVIndex.I p1 3 = 1 ∧ DucciIVIndex.I p1 6 = 1 ∧ DucciIVIndex.I p1 9 = 1 ∧
      DucciIVIndex.I p1 18 = 6 := by
  have h6 := I_eq_one_of_rel p1 (d := 6) (by norm_num) (by norm_num) rel1_6
  have h9 := I_eq_one_of_rel p1 (d := 9) (by norm_num) (by norm_num) rel1_9
  have h3 : DucciIVIndex.I p1 3 = 1 := by
    have := DucciIVIndex.I_dvd_of_dvd p1 6 (b := 3) (by norm_num)
    rw [h6] at this; exact Nat.dvd_one.mp this
  refine ⟨h3, h6, h9, ?_⟩
  have hd6 : DucciIVIndex.I p1 18 ∣ 6 :=
    (DucciIVIndex.B_eq_multiples p1 18 ⟨6, by norm_num⟩).mp ⟨8137416, by norm_num, rel1_18⟩
  have hn2 : ¬ DucciIVIndex.I p1 18 ∣ 2 := by
    intro h
    obtain ⟨a, -, hr⟩ := (DucciIVIndex.B_eq_multiples p1 18 ⟨2, by norm_num⟩).mpr h
    exact no1_2 a hr
  have hn3 : ¬ DucciIVIndex.I p1 18 ∣ 3 := by
    intro h
    obtain ⟨a, -, hr⟩ := (DucciIVIndex.B_eq_multiples p1 18 ⟨3, by norm_num⟩).mpr h
    exact no1_3 a hr
  have hmem : DucciIVIndex.I p1 18 ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨hd6, by norm_num⟩
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact absurd (h ▸ (by norm_num : (1 : ℕ) ∣ 2)) hn2
  · exact absurd (h ▸ (by norm_num : (2 : ℕ) ∣ 2)) hn2
  · exact absurd (h ▸ (by norm_num : (3 : ℕ) ∣ 3)) hn3
  · exact h

end P1

/-! ### The prime `149 662 153` -/

section P2

abbrev p2 : ℕ := 149662153
abbrev z2 : ℕ := 42174937

theorem prime_p2 : p2.Prime :=
  prime_chunks p2 (by norm_num) (by norm_num) (by decide +kernel)

instance : Fact p2.Prime := ⟨prime_p2⟩
instance : NeZero p2 := ⟨by norm_num⟩

theorem z2_prim : IsPrimitiveRoot (z2 : ZMod p2) 18 :=
  isPrimitiveRoot_18 p2 z2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rel2_6 : DucciStride.Rel p2 6 41572820 1 :=
  rel_of_pm p2 z2 z2_prim 6 _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem rel2_9 : DucciStride.Rel p2 9 116403896 1 :=
  rel_of_pm p2 z2 z2_prim 9 _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem rel2_18 : DucciStride.Rel p2 18 83145640 2 :=
  rel_of_pm p2 z2 z2_prim 18 _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem no2_1 : ∀ a, ¬ DucciStride.Rel p2 18 a 1 :=
  not_rel p2 z2 z2_prim (by norm_num) 1 11 11 18707769 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- At `p = 149662153`: `I₃ = I₆ = I₉ = 1` and `I₁₈ = 2`, so `|B(18,p)| = 9`. -/
theorem closures_149662153 :
    DucciIVIndex.I p2 3 = 1 ∧ DucciIVIndex.I p2 6 = 1 ∧ DucciIVIndex.I p2 9 = 1 ∧
      DucciIVIndex.I p2 18 = 2 := by
  have h6 := I_eq_one_of_rel p2 (d := 6) (by norm_num) (by norm_num) rel2_6
  have h9 := I_eq_one_of_rel p2 (d := 9) (by norm_num) (by norm_num) rel2_9
  have h3 : DucciIVIndex.I p2 3 = 1 := by
    have := DucciIVIndex.I_dvd_of_dvd p2 6 (b := 3) (by norm_num)
    rw [h6] at this; exact Nat.dvd_one.mp this
  refine ⟨h3, h6, h9, ?_⟩
  have hd2 : DucciIVIndex.I p2 18 ∣ 2 :=
    (DucciIVIndex.B_eq_multiples p2 18 ⟨2, by norm_num⟩).mp ⟨83145640, by norm_num, rel2_18⟩
  have hn1 : ¬ DucciIVIndex.I p2 18 ∣ 1 := by
    intro h
    obtain ⟨a, -, hr⟩ := (DucciIVIndex.B_eq_multiples p2 18 ⟨1, by norm_num⟩).mpr h
    exact no2_1 a hr
  have hmem : DucciIVIndex.I p2 18 ∈ Nat.divisors 2 := Nat.mem_divisors.mpr ⟨hd2, by norm_num⟩
  have hdiv : Nat.divisors 2 = {1, 2} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact absurd (h ▸ (by norm_num : (1 : ℕ) ∣ 1)) hn1
  · exact h

end P2

end DucciIVWitnesses18
