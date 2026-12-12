module
public import Formalizations.Dynamics.Ducci.DucciIIISize
public import Formalizations.Dynamics.Ducci.DucciFourier
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.LinearCombination

/-!
# The length-eight spectrum and the exceptional half-turn criterion


## Results and constructions

* `DucciIIIEight.fourth`
* `DucciIIIEight.trace_sq`
* `DucciIIIEight.product`
* `DucciIIIEight.spectrum`
* `DucciIIIEight.cop`
* `DucciIIIEight.power_iff`
* `DucciIIIEight.phase`
* `DucciIIIEight.two_pow_iff`
* `DucciIIIEight.orders`
* `DucciIIIEight.divides`
* `DucciIIIEight.valuations`
* `DucciIIIEight.exceptional_signs`
* `DucciIIIEight.exceptional_valuations`
* `DucciIIIEight.exceptional`
* `DucciIIIEight.card`
* `DucciIIIEight.exists_trace`
* `DucciIIIEight.card_root`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEight
open DucciReversal DucciReturn DucciRadical
open scoped Classical

variable {F : Type*} [Field F] {z : F}

def plus (z : F) := 2 + (z + z⁻¹)
def minus (z : F) := 2 - (z + z⁻¹)

theorem fourth (hz : IsPrimitiveRoot z 8) : z^4 = -1 := by
  have h : (z^4)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  exact (sq_eq_one_iff.mp h).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem trace_sq {x : F} (h : x^4 = -1) : (x + x⁻¹)^2 = 2 := by
  have hn : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 4 ≠ 0)] at h
    exact (neg_ne_zero.mpr one_ne_zero) h.symm
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  rw [← mul_pow, add_mul, inv_mul_cancel₀ hn]
  linear_combination h

theorem product (hz : IsPrimitiveRoot z 8) : plus z * minus z = 2 := by
  unfold plus minus
  linear_combination -trace_sq (fourth hz)

theorem spectrum (hz : IsPrimitiveRoot z 8) (e j : ℕ) :
    (∀ x : F, x^8 = 1 → 1+x ≠ 0 → plus x ^ e = x ^ (4*j)) ↔
      (2 : F)^e = 1 ∧ plus z ^ e = (-1)^j ∧ minus z ^ e = (-1)^j := by
  have h4 := fourth hz
  have hn : (-1 : F) ≠ 1 := by
    rw [← h4]
    exact hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  constructor
  · intro h
    have aux (x : F) (hx : x^4 = -1) : plus x ^ e = (-1)^j := by
      have hh : x^8 = 1 := by
        rw [show 8 = 4*2 by decide, pow_mul, hx, neg_one_sq]
      have hne : 1+x ≠ 0 := by
        intro he
        rw [eq_neg_of_add_eq_zero_right he, (by decide : Even 4).neg_pow, one_pow] at hx
        exact hn hx.symm
      rw [h x hh hne, pow_mul, hx]
    have ha := aux z h4
    have hb := aux (-z) (by rw [(by decide : Even 4).neg_pow, h4])
    rw [show plus (-z) = minus z by simp [plus, minus, sub_eq_add_neg, add_comm]] at hb
    refine ⟨?_, ha, hb⟩
    rw [← product hz, mul_pow, ha, hb, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  · rintro ⟨h2,ha,hb⟩ x hx hx1
    have hx0 : x ≠ 0 := by
      intro he
      rw [he, zero_pow (by decide : 8 ≠ 0)] at hx
      exact zero_ne_one hx
    have hh : (x^4)^2 = 1 := by rw [← pow_mul]; exact hx
    rw [pow_mul]
    rcases sq_eq_one_iff.mp hh with hu | hu
    · rw [hu, one_pow]
      have hh' : (x^2)^2 = 1 := by rw [← pow_mul]; exact hu
      rcases sq_eq_one_iff.mp hh' with hv | hv
      · have hx' : x = 1 := (sq_eq_one_iff.mp hv).resolve_right (by
          intro h; exact hx1 (by rw [h, add_neg_cancel]))
        rw [hx', show plus (1 : F) = 2^2 by norm_num [plus], pow_right_comm, h2, one_pow]
      · have ht : x + x⁻¹ = 0 := by
          apply mul_right_cancel₀ hx0
          rw [add_mul, inv_mul_cancel₀ hx0, ← pow_two, hv, neg_add_cancel, zero_mul]
        rw [plus, ht, add_zero, h2]
    · rw [hu]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((trace_sq hu).trans (trace_sq h4).symm) with h | h
      · rw [plus, h]; exact ha
      · rw [plus, h, ← sub_eq_add_neg]; exact hb

variable {p : ℕ} [Fact p.Prime]

def W (p : ℕ) [Fact p.Prime] := D p 8 ^ 2 * (H p 8)⁻¹

theorem cop (hp : p ≠ 2) : Nat.Coprime p 8 := by
  have h : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    hp (((Fact.out : p.Prime).dvd_iff_eq (by decide : 2 ≠ 1)).mp h)
  exact h.symm.pow_right 3

variable [CharP F p]

theorem power_iff (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) (e b : ℕ) :
    W p ^ e = H p 8 ^ b ↔
      ∀ x : F, x^8 = 1 → 1+x ≠ 0 → plus x ^ e = x ^ b := by
  have ht : W p ^ e = H p 8 ^ b ↔ D p 8 ^ (2*e) = H p 8 ^ (b+e) := by
    rw [DucciFirstReturn.even_return_factorization _ _ commute, pow_add, mul_left_inj]
    rfl
  rw [ht, ← rel_iff, DucciFourier.rel (ZMod.castHom (dvd_refl p) F) hz (cop hp)]
  refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun _ => ?_
  have h0 : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 8 ≠ 0)] at hx
    exact zero_ne_one hx
  have hh : (1+x)^2 = plus x * x := by
    rw [plus, add_mul, add_mul, inv_mul_cancel₀ h0]
    ring
  rw [pow_mul, hh, mul_pow, pow_add, mul_left_inj' (pow_ne_zero e h0)]

theorem phase (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) (e j : ℕ) :
    W p ^ e = H p 8 ^ (4*j) ↔
      (2 : F)^e = 1 ∧ plus z ^ e = (-1)^j ∧ minus z ^ e = (-1)^j :=
  (power_iff hp hz e (4*j)).trans (spectrum hz e j)

theorem two_pow_iff (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (e : ℕ) :
    (2 : F)^e = 1 ↔ (2 : ZMod p)^e = 1 := by
  let f := ZMod.castHom (dvd_refl p) F
  conv_rhs => rw [← f.injective.eq_iff]
  rw [map_pow, map_ofNat, map_one]

private theorem eq_lcm {a b c : ℕ} (h : ∀ e, a ∣ e ↔ b ∣ e ∧ c ∣ e) :
    a = Nat.lcm b c :=
  Nat.dvd_antisymm ((h _).mpr ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩)
    (Nat.lcm_dvd_iff.mpr ((h a).mp dvd_rfl))

theorem orders (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) :
    let w := orderOf (W p)
    let m := orderOf (2 : ZMod p)
    let a := orderOf (plus z)
    let b := orderOf (minus z)
    w = Nat.lcm a b ∧ w = Nat.lcm m a ∧ w = Nat.lcm m b := by
  have h (e : ℕ) :
      (orderOf (W p) ∣ e ↔ orderOf (plus z) ∣ e ∧ orderOf (minus z) ∣ e) ∧
      (orderOf (W p) ∣ e ↔ orderOf (2 : ZMod p) ∣ e ∧ orderOf (plus z) ∣ e) ∧
      (orderOf (W p) ∣ e ↔ orderOf (2 : ZMod p) ∣ e ∧ orderOf (minus z) ∣ e) := by
    have hh := phase hp hz e 0
    simp only [Nat.mul_zero, pow_zero] at hh
    simp only [orderOf_dvd_iff_pow_eq_one, hh, ← two_pow_iff p F, ← product hz, mul_pow]
    constructor
    · exact ⟨And.right, fun h => ⟨by rw [h.1, h.2, one_mul], h⟩⟩
    constructor
    · exact ⟨fun h => ⟨h.1, h.2.1⟩,
        fun ⟨h, ha⟩ => ⟨h, ha, by rwa [ha, one_mul] at h⟩⟩
    · exact ⟨fun h => ⟨h.1, h.2.2⟩,
        fun ⟨h, hb⟩ => ⟨h, by rwa [hb, mul_one] at h, hb⟩⟩
  exact ⟨eq_lcm fun e => (h e).1, eq_lcm fun e => (h e).2.1, eq_lcm fun e => (h e).2.2⟩

theorem divides (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) :
    orderOf (2 : ZMod p) ∣ orderOf (W p) ∧
    orderOf (plus z) ∣ orderOf (W p) ∧ orderOf (minus z) ∣ orderOf (W p) := by
  obtain ⟨h, h', _⟩ := orders hp hz
  exact ⟨h' ▸ Nat.dvd_lcm_left _ _, h ▸ Nat.dvd_lcm_left _ _, h ▸ Nat.dvd_lcm_right _ _⟩

theorem valuations (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) (ℓ : ℕ) :
    let w := (orderOf (W p)).factorization ℓ
    let m := (orderOf (2 : ZMod p)).factorization ℓ
    let a := (orderOf (plus z)).factorization ℓ
    let b := (orderOf (minus z)).factorization ℓ
    w = max a b ∧ w = max m a ∧ w = max m b := by
  have hw := (orderOf_pos (W p)).ne'
  obtain ⟨hm, ha, hb⟩ := divides hp hz
  have aux {a b : ℕ} (h : orderOf (W p) = Nat.lcm a b)
      (ha : a ∣ orderOf (W p)) (hb : b ∣ orderOf (W p)) :
      (orderOf (W p)).factorization ℓ = max (a.factorization ℓ) (b.factorization ℓ) := by
    rw [h, Nat.factorization_lcm (ne_zero_of_dvd_ne_zero hw ha) (ne_zero_of_dvd_ne_zero hw hb),
      Finsupp.sup_apply]
  obtain ⟨h, h', h''⟩ := orders hp hz
  exact ⟨aux h ha hb, aux h' hm ha, aux h'' hm hb⟩

private theorem half_one {G : Type*} [Monoid G] {x : G} {w : ℕ}
    (hw : w ≠ 0) (he : Even w) (hx : orderOf x ∣ w) :
    x^(w/2) = 1 ↔ (orderOf x).factorization 2 < w.factorization 2 := by
  have hx0 := ne_zero_of_dvd_ne_zero hw hx
  obtain ⟨d, hd⟩ := hx
  have hd0 : d ≠ 0 := by intro h; rw [h, mul_zero] at hd; exact hw hd
  rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd (even_iff_two_dvd.mp he),
    Nat.mul_comm 2, hd, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hx0),
    Nat.factorization_mul hx0 hd0, Finsupp.add_apply,
    Nat.prime_two.dvd_iff_one_le_factorization hd0]
  omega

private theorem half_neg {x : F} {w : ℕ} (hn : (-1 : F) ≠ 1)
    (hw : w ≠ 0) (he : Even w) (hx : orderOf x ∣ w) :
    x^(w/2) = -1 ↔ (orderOf x).factorization 2 = w.factorization 2 := by
  have hs : (x^(w/2))^2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp he)]
    exact orderOf_dvd_iff_pow_eq_one.mp hx
  have hh : x^(w/2) = -1 ↔ ¬ x^(w/2) = 1 :=
    ⟨fun h h' => hn (h.symm.trans h'), fun h => (sq_eq_one_iff.mp hs).resolve_left h⟩
  have hle := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hw hx) hw).mpr hx 2
  rw [hh, half_one hw he hx]
  omega

theorem exceptional_signs (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) :
    let w := orderOf (W p)
    W p ^ (w/2) = H p 8 ^ 4 ↔
      (2 : ZMod p)^(w/2) = 1 ∧ plus z ^ (w/2) = -1 ∧ minus z ^ (w/2) = -1 := by
  intro w
  simpa only [Nat.mul_one, pow_one, two_pow_iff p F] using phase hp hz (w/2) 1

theorem exceptional_valuations (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) :
    let w := orderOf (W p)
    Even w ∧ W p ^ (w/2) = H p 8 ^ 4 ↔
      (orderOf (2 : ZMod p)).factorization 2 < w.factorization 2 ∧
      (orderOf (plus z)).factorization 2 = w.factorization 2 ∧
      (orderOf (minus z)).factorization 2 = w.factorization 2 := by
  intro w
  have hw : w ≠ 0 := (orderOf_pos _).ne'
  obtain ⟨hm, ha, hb⟩ := divides hp hz
  have hn : (-1 : F) ≠ 1 := by
    rw [← fourth hz]
    exact hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hs := exceptional_signs hp hz
  dsimp only at hs
  rw [hs]
  constructor
  · rintro ⟨he,h2,h₁,h₂⟩
    exact ⟨(half_one hw he hm).mp h2, (half_neg hn hw he ha).mp h₁,
      (half_neg hn hw he hb).mp h₂⟩
  · rintro ⟨h2,h₁,h₂⟩
    have he : Even w :=
      even_iff_two_dvd.mpr (Nat.dvd_of_factorization_pos (by omega : w.factorization 2 ≠ 0))
    exact ⟨he, (half_one hw he hm).mpr h2, (half_neg hn hw he ha).mpr h₁,
      (half_neg hn hw he hb).mpr h₂⟩

theorem exceptional (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) :
    let w := orderOf (W p)
    Even w ∧ W p ^ (w/2) = H p 8 ^ 4 ↔
      (orderOf (2 : ZMod p)).factorization 2 < (orderOf (plus z)).factorization 2 := by
  dsimp only
  have hev := exceptional_valuations hp hz
  dsimp only at hev
  rw [hev]
  have h := valuations hp hz 2
  dsimp only at h
  omega

theorem card (hp : p ≠ 2) (hz : IsPrimitiveRoot z 8) :
    let m := orderOf (2 : ZMod p)
    let a := orderOf (plus z)
    let w := Nat.lcm m a
    (B p 8).ncard = 8 / Nat.gcd 8
      (if m.factorization 2 < a.factorization 2 then (w+8)/2 else w) := by
  have h := DucciIIISize.even (by decide : 3 ≤ 8) (cop hp) (by decide)
  change (B p 8).ncard = 8 / Nat.gcd 8
    (if Even (orderOf (W p)) ∧ W p ^ (orderOf (W p)/2) = H p 8 ^ 4
      then (orderOf (W p)+8)/2 else orderOf (W p)) at h
  have he := exceptional hp hz
  dsimp only at he
  simp only [he] at h
  rw [(orders hp hz).2.1] at h
  exact h

theorem exists_trace (hp : p ≠ 2) {r : F} (hr : r^2 = 2) :
    ∃ z : AlgebraicClosure F, IsPrimitiveRoot z 8 ∧
      algebraMap F (AlgebraicClosure F) r = z + z⁻¹ := by
  have hn : NeZero ((8 : ℕ) : F) :=
    ⟨fun h => (Fact.out : p.Prime).coprime_iff_not_dvd.mp (cop hp)
      ((CharP.cast_eq_zero_iff F p 8).mp h)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) 8
  have hs : (algebraMap F (AlgebraicClosure F) r)^2 = (z + z⁻¹)^2 := by
    rw [← map_pow, hr, map_ofNat, trace_sq (fourth hz)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact ⟨z, hz, h⟩
  · refine ⟨-z, ?_, by rw [h, neg_add, inv_neg]⟩
    rw [show -z = z^5 by rw [show 5 = 4+1 by decide, pow_succ, fourth hz, neg_one_mul]]
    exact hz.pow_of_coprime 5 (by decide)

theorem card_root (hp : p ≠ 2) {r : F} (hr : r^2 = 2) :
    let m := orderOf (2 : ZMod p)
    let a := orderOf (2+r)
    let w := Nat.lcm m a
    (B p 8).ncard = 8 / Nat.gcd 8
      (if m.factorization 2 < a.factorization 2 then (w+8)/2 else w) := by
  obtain ⟨z, hz, ht⟩ := exists_trace hp hr
  let f := algebraMap F (AlgebraicClosure F)
  have he : orderOf (plus z) = orderOf (2+r) := by
    have h : orderOf (f (2+r)) = orderOf (2+r) :=
      orderOf_injective f.toMonoidHom f.injective _
    rw [map_add, map_ofNat, show f r = z + z⁻¹ from ht] at h
    exact h
  have h := card hp hz
  dsimp only at h
  rw [he] at h
  exact h

end DucciIIIEight
