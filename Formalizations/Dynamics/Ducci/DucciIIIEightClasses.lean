module
public import Formalizations.Dynamics.Ducci.DucciIIIEight
public import Formalizations.Dynamics.Ducci.DucciIIIFrobenius

/-!
# Classification at length eight for odd primes outside the class one modulo sixteen


## Results and constructions

* `DucciIIIEightClasses.root`
* `DucciIIIEightClasses.power_nine`
* `DucciIIIEightClasses.three_five`
* `DucciIIIEightClasses.nine`
* `DucciIIIEightClasses.seven`
* `DucciIIIEightClasses.outside_one`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightClasses
open DucciIIIEight DucciRadical

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]

private theorem residue {d e : ℕ} (he : e % 8 = 4) (hd : d ∣ e*2) (hn : ¬ d ∣ e) :
    d % 16 = 8 := by
  obtain ⟨k,hk⟩ := hd
  have ho : Odd k := by
    rcases Nat.even_or_odd k with h | h
    · obtain ⟨t, ht⟩ := even_iff_two_dvd.mp h
      rw [ht, Nat.mul_comm 2 t, ← Nat.mul_assoc] at hk
      exact (hn ⟨t, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hk⟩).elim
    · exact h
  have h8 : 8 ∣ d := (ho.coprime_two_left.pow_left 3).dvd_of_dvd_mul_right
    (by rw [← hk]; norm_num; omega)
  have h16 : ¬ 16 ∣ d := by
    intro h
    have hh := h.trans (show d ∣ e*2 from ⟨k,hk⟩)
    omega
  omega

private theorem numeric {m a e : ℕ} (he : e % 8 = 4)
    (hm : m ∣ e) (ha : a ∣ e*2) (hn : ¬ a ∣ e) :
    m.factorization 2 < 3 ∧ a.factorization 2 = 3 ∧
      8 / Nat.gcd 8 ((Nat.lcm m a + 8)/2) = 1 := by
  have hm0 := ne_zero_of_dvd_ne_zero (by omega : e ≠ 0) hm
  have ha0 := ne_zero_of_dvd_ne_zero (by omega : e*2 ≠ 0) ha
  have har := residue he ha hn
  have hw := residue he (Nat.lcm_dvd_iff.mpr ⟨hm.trans (Nat.dvd_mul_right e 2), ha⟩)
    (fun h => hn ((Nat.lcm_dvd_iff.mp h).2))
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have hh := ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h).trans hm
    norm_num at hh
    omega
  · have h3 := Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) ha0
    have h4 := Nat.prime_two.pow_dvd_iff_le_factorization (k := 4) ha0
    norm_num at h3 h4
    omega
  · rw [Nat.gcd_eq_left (by omega : 8 ∣ (Nat.lcm m a + 8)/2)]

variable [CharP F p]

theorem root {k : ℕ} (hk : p^k % 16 = 9) {z : F} (hz : IsPrimitiveRoot z 16) :
    let v := z^2 + (z^2)⁻¹
    v^2 = 2 ∧ (orderOf (2 : ZMod p)).factorization 2 < 3 ∧
      (orderOf (2+v)).factorization 2 = 3 ∧ (B p 8).ncard = 1 := by
  intro v
  let u := z+z⁻¹
  have hz0 := hz.ne_zero (by decide)
  have h8 : z^8 = -1 := (hz.pow (a := 8) (b := 2) (by decide) rfl).eq_neg_one_of_two_right
  have hn : (-1 : F) ≠ 1 := by
    rw [← h8]
    exact hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hv : v^2 = 2 := trace_sq (by rw [← pow_mul]; exact h8)
  have hu : u^2 = 2+v := by
    unfold u v
    rw [← inv_pow]
    linear_combination 2 * mul_inv_cancel₀ hz0
  have hv0 : v ≠ 0 := by
    intro h
    apply hn
    symm
    apply eq_neg_of_add_eq_zero_left
    rw [one_add_one_eq_two, ← hv, h, zero_pow (by decide : 2 ≠ 0)]
  have hu0 : u ≠ 0 := by
    intro h
    have h2 : z^2 = -1 := by
      have hh := congrArg (· * z) h
      unfold u at hh
      rw [add_mul, inv_mul_cancel₀ hz0, ← pow_two, zero_mul] at hh
      exact eq_neg_of_add_eq_zero_left hh
    exact hz.pow_ne_one_of_pos_of_lt (by decide : 4 ≠ 0) (by decide)
      (by rw [show 4 = 2*2 by decide, pow_mul, h2, neg_one_sq])
  have hf : z^(p^k) = -z := by
    rw [← Nat.mod_add_div (p^k) 16, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one, hk,
      show 9 = 8+1 by decide, pow_succ, h8, neg_one_mul]
  have hvq : v^(p^k) = v := by
    unfold v
    rw [add_pow_char_pow, inv_pow, pow_right_comm z 2, hf, neg_sq]
  have huq : u^(p^k) = -u := by
    unfold u
    rw [add_pow_char_pow, inv_pow, hf, inv_neg, neg_add]
  let e := (p^k-1)/2
  have he : 2*e+1 = p^k := by unfold e; omega
  have h2 : (2 : F)^e = 1 := by
    apply mul_right_cancel₀ hv0
    rw [← hv, ← pow_mul, ← pow_succ, he, hvq, one_mul]
  have ha : (2+v)^e = -1 := by
    apply mul_right_cancel₀ hu0
    rw [← hu, ← pow_mul, ← pow_succ, he, huq, neg_one_mul]
  have hm := orderOf_dvd_iff_pow_eq_one.mpr ((two_pow_iff p F e).mp h2)
  have hd : orderOf (2+v) ∣ e*2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul, ha, neg_one_sq])
  have hne : ¬ orderOf (2+v) ∣ e := fun h =>
    hn (ha.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨hr,ht,hcard⟩ := numeric (by omega : e % 8 = 4) hm hd hne
  refine ⟨hv,hr,ht,?_⟩
  have hp : p ≠ 2 := by
    intro h
    have hh : (2 : F) ≠ 0 := hv ▸ pow_ne_zero 2 hv0
    exact hh (by simpa using (CharP.cast_eq_zero_iff F p 2).mpr h.dvd)
  have hc := card_root hp hv
  dsimp only at hc
  rw [ite_eq_left (hr.trans_eq ht.symm)] at hc
  exact hc.trans hcard

theorem power_nine {k : ℕ} (hk : p^k % 16 = 9) : (B p 8).ncard = 1 := by
  have hk0 : k ≠ 0 := by intro h; rw [h, pow_zero] at hk; omega
  have hc : Nat.Coprime 16 p := by
    have hh : ¬ 2 ∣ p := fun h => by have := h.trans (dvd_pow_self p hk0); omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hh).pow_left 4
  have : NeZero ((16 : ℕ) : ZMod p) := ⟨((ZMod.isUnit_iff_coprime 16 p).mpr hc).ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) 16
  exact (root hk hz).2.2.2

theorem three_five (h : p % 8 = 3 ∨ p % 8 = 5) : (B p 8).ncard = 1 := by
  apply power_nine (k := 2)
  have hh : p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 11 ∨ p % 16 = 13 := by omega
  rw [Nat.pow_mod]
  rcases hh with h | h | h | h <;> rw [h]

theorem nine (h : p % 16 = 9) : (B p 8).ncard = 1 :=
  power_nine (k := 1) (by rwa [pow_one])

theorem seven (h : p % 8 = 7) : (B p 8).ncard = 8 :=
  (DucciIIIFrobenius.criterion (p := p) (t := 1) (by decide : 3 ≤ 8)
    (by rw [pow_one]; omega)).2

theorem outside_one (hp : p ≠ 2) (h : p % 16 ≠ 1) :
    (B p 8).ncard = if p % 8 = 7 then 8 else 1 := by
  split_ifs with h7
  · exact seven h7
  by_cases h9 : p % 16 = 9
  · exact nine h9
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  exact three_five (by omega)

end DucciIIIEightClasses
