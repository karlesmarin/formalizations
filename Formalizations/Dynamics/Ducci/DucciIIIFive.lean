module
public import Formalizations.Dynamics.Ducci.DucciFourier
public import Formalizations.Dynamics.Ducci.DucciFullOrder
public import Formalizations.Dynamics.Ducci.DucciRatios
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Length-five shift criteria over prime fields and their extensions


## Results and constructions

* `DucciIIIFive.epsilon_sq`
* `DucciIIIFive.values`
* `DucciIIIFive.coordinates`
* `DucciIIIFive.card_of_embedding`
* `DucciIIIFive.card`
* `DucciIIIFive.exists_root`
* `DucciIIIFive.conjugate`
* `DucciIIIFive.card_of_quadratic`
-/

@[expose] public section
noncomputable section
namespace DucciIIIFive
open DucciReversal DucciReturn DucciRadical

variable {F : Type*} [Field F] {z w : F}

def epsilon (z : F) := 1 + z + z⁻¹

private theorem cyclo (hw : w ^ 5 = 1) (hne : w ≠ 1) :
    w^4 + w^3 + w^2 + w + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hw

private theorem product (hz : IsPrimitiveRoot z 5) : z * epsilon z = z^2 + z + 1 := by
  rw [epsilon, mul_add, mul_inv_cancel₀ (hz.ne_zero (by decide))]
  ring

theorem epsilon_sq (hz : IsPrimitiveRoot z 5) : epsilon z ^ 2 = epsilon z + 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (hz.ne_zero (by decide)))
  linear_combination (z * epsilon z + z^2 + 1) * product hz +
    cyclo hz.pow_eq_one (hz.ne_one (by decide))

theorem values (hz : IsPrimitiveRoot z 5) (hw : w^5 = 1) (hne : w ≠ 1) :
    (1+w)^2 = w * epsilon z ^ 2 ∨ (1+w)^2 * epsilon z ^ 2 = w := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (1+w)^2 * epsilon z ^ 2), ← mul_eq_zero]
  linear_combination epsilon z ^ 2 * cyclo hw hne -
    w * (1+w)^2 * (epsilon z ^ 2 + epsilon z - 1) * epsilon_sq hz

theorem coordinates (hz : IsPrimitiveRoot z 5) (h2 : (2 : F) ≠ 0) (t : ℕ) :
    (∀ w : F, w^5 = 1 → 1+w ≠ 0 → (1+w)^(2*t) = w^t) ↔
      orderOf (2 : F) ∣ 2*t ∧ orderOf (epsilon z) ∣ 2*t := by
  rw [orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    constructor
    · simpa only [one_add_one_eq_two, one_pow] using h 1 (one_pow _) (by rwa [one_add_one_eq_two])
    have hh := h z hz.pow_eq_one (DucciRatios.one_add_ne_zero (by decide) hz)
    have hsq : (1+z)^2 = z * epsilon z ^ 2 := by
      rw [epsilon_sq hz]
      linear_combination -product hz
    rw [pow_mul, hsq, mul_pow, ← pow_mul] at hh
    exact mul_left_cancel₀ (pow_ne_zero t (hz.ne_zero (by decide))) (hh.trans (mul_one _).symm)
  · rintro ⟨h, he⟩ w hw _
    by_cases h1 : w = 1
    · rw [h1, one_add_one_eq_two, h, one_pow]
    rcases values hz hw h1 with hs | hs
    · rw [pow_mul, hs, mul_pow, ← pow_mul, he, mul_one]
    · have hh := congrArg (fun u : F => u^t) hs
      simpa only [mul_pow, ← pow_mul, he, mul_one] using hh

variable {p : ℕ} [Fact p.Prime]

theorem card_of_embedding (f : ZMod p →+* F) (hp : ¬ p ∣ 2*5) (hz : IsPrimitiveRoot z 5) :
    (B p 5).ncard = if ¬ 5 ∣ orderOf (2 : F) ∧ ¬ 5 ∣ orderOf (epsilon z) then 5 else 1 := by
  have P : Nat.Prime 5 := by decide
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hh : (2 : ZMod p) = 0 := f.injective (by rw [map_ofNat, map_zero, h])
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hh)
    exact hp (hdiv.trans (Nat.dvd_mul_right 2 5))
  have hc := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h : p ∣ 5 => hp (h.trans (Nat.dvd_mul_left 5 2)))
  let w := orderOf (D p 5 ^ 2 * (H p 5)⁻¹)
  have hw (t : ℕ) : w ∣ t ↔ orderOf (2 : F) ∣ 2*t ∧ orderOf (epsilon z) ∣ 2*t := by
    have he := DucciFirstReturn.even_return_iff_phase (D p 5) (H p 5) commute t t
    rw [mul_inv_cancel] at he
    unfold w
    rw [orderOf_dvd_iff_pow_eq_one, ← he, ← rel_iff, DucciFourier.rel f hz hc, coordinates hz h2]
  have h5 : ¬ 5 ∣ w ↔ ¬ 5 ∣ orderOf (2 : F) ∧ ¬ 5 ∣ orderOf (epsilon z) := by
    constructor
    · intro h
      obtain ⟨ha, hb⟩ := (hw w).mp dvd_rfl
      have hh : ¬ 5 ∣ 2*w := fun k => h ((P.dvd_mul.mp k).resolve_left (by decide))
      exact ⟨fun k => hh (k.trans ha), fun k => hh (k.trans hb)⟩
    · rintro ⟨ha,hb⟩ h
      have hd : w ∣ orderOf (2 : F) * orderOf (epsilon z) := by
        apply (hw _).mpr
        exact ⟨(Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_left _ _),
          (Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_left _ _)⟩
      exact (P.dvd_mul.mp (h.trans hd)).elim ha hb
  have ho : orderOf (H p 5) = 5 := DucciPrimeOrder.full (by decide) hp
  have hf := DucciReturn.odd p 5 (by rw [ho]; exact ⟨2, rfl⟩)
  rw [ho] at hf
  let d := Nat.gcd (orderOf (D p 5)) 2
  have hb : (B p 5).ncard = 5 / Nat.gcd 5 (3 * (w * d)) := DucciFullOrder.card hf ho
  have hd : ¬ 5 ∣ d := fun h => (by decide : ¬ 5 ∣ 2) (h.trans (Nat.gcd_dvd_right _ _))
  rw [hb]
  by_cases h : 5 ∣ w
  · rw [ite_eq_right (mt h5.mpr (not_not.mpr h)), Nat.gcd_eq_left
        ((h.trans (Nat.dvd_mul_right w d)).trans (Nat.dvd_mul_left _ _))]
  · have hn : ¬ 5 ∣ 3 * (w * d) := by simp only [P.dvd_mul]; omega
    rw [ite_eq_left (h5.mp h), (P.coprime_iff_not_dvd.mpr hn).gcd_eq_one]

theorem card (hp : p % 5 = 1) {ζ : ZMod p} (hz : IsPrimitiveRoot ζ 5) :
    (B p 5).ncard = if ¬ 5 ∣ orderOf (2 : ZMod p) ∧ ¬ 5 ∣ orderOf (epsilon ζ) then 5 else 1 := by
  have h1 := (Fact.out : p.Prime).one_lt
  apply card_of_embedding (RingHom.id _) _ hz
  rw [(Fact.out : p.Prime).dvd_mul]
  exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩

theorem exists_root (hp : p % 5 = 1) : ∃ ζ : ZMod p, IsPrimitiveRoot ζ 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : 5 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 5 hd
  refine ⟨u.val, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [orderOf_units]
  exact hu

theorem conjugate {x y : F} (hx : x^2 = x + 1) (hy : y^2 = y + 1) :
    5 ∣ orderOf x ↔ 5 ∣ orderOf y := by
  by_cases he : x = y
  · rw [he]
  have hxy : x*y = -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    linear_combination y * hx - x * hy
  have swap (a b : F) (h : a*b = -1) : 5 ∣ orderOf a → 5 ∣ orderOf b := by
    intro hd
    have hh : orderOf a ∣ 2 * orderOf b := by
      rw [orderOf_dvd_iff_pow_eq_one]
      calc
        _ = (a*b)^(2 * orderOf b) := by
          rw [mul_pow, pow_mul b, pow_right_comm b, pow_orderOf_eq_one, one_pow, mul_one]
        _ = 1 := by rw [h, pow_mul, neg_sq, one_pow, one_pow]
    exact (((by decide : Nat.Prime 5).dvd_mul).mp (hd.trans hh)).resolve_left (by decide)
  exact ⟨swap x y hxy, swap y x ((mul_comm y x).trans hxy)⟩

theorem card_of_quadratic (hp : p % 5 = 1) {u : ZMod p} (hu : u^2 = u + 1) :
    (B p 5).ncard = if ¬ 5 ∣ orderOf (2 : ZMod p) ∧ ¬ 5 ∣ orderOf u then 5 else 1 := by
  obtain ⟨ζ, hz⟩ := exists_root hp
  simpa only [conjugate (epsilon_sq hz) hu] using card hp hz

end DucciIIIFive
