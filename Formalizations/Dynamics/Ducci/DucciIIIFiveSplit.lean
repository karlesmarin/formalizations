module
public import Formalizations.Dynamics.Ducci.DucciIIIChebotarev
public import Formalizations.Dynamics.Ducci.DucciIIIFiveKummer
public import Formalizations.Dynamics.Ducci.DucciIIITower
import Mathlib.Tactic.LinearCombination

/-!
# Residue-field tests for complete splitting in the length-five towers


## Results and constructions

* `DucciIIIFiveSplit.conjugate_power`
* `DucciIIIFiveSplit.test_iff`
* `DucciIIIFiveSplit.radical_iff`
* `DucciIIIFiveSplit.fixes_pair`
* `DucciIIIFiveSplit.identity_iff`
* `DucciIIIFiveSplit.density`
-/

@[expose] public section
noncomputable section
namespace DucciIIIFiveSplit

open DucciIIIChebotarev DucciIIIFive DucciIIIResidual
open NumberField IsCyclotomicExtension DucciPrimeDensity
open scoped Classical
attribute [local instance] Ideal.Quotient.field

def test (k p : ℕ) : Prop :=
  let t := (p-1) / 5^k
  (2 : ZMod p)^t = 1 ∧ ∀ u : ZMod p, u^2 = u+1 → u^t = 1

def level (d k p : ℕ) : Prop := 5^d ∣ p-1 ∧ test k p

theorem conjugate_power {L : Type*} [Field L] {a b : L} (ha : a^2 = a+1) (hb : b^2 = b+1)
    {t : ℕ} (ht : Even t) : a^t = 1 ↔ b^t = 1 := by
  by_cases h : a = b
  · rw [h]
  have hh : a*b = -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination b * ha - a * hb
  have he : a^t * b^t = 1 := by rw [← mul_pow, hh, ht.neg_pow, one_pow]
  constructor <;> intro hx <;> simpa only [hx, one_mul, mul_one] using he

variable {p k d : ℕ} [Fact p.Prime]

theorem test_iff {L : Type*} [Field L] [CharP L p] {e : L} (he : e^2 = e+1)
    (hp : p % 5 = 1) {t : ℕ} (hm : p = 5^k*t+1) :
    test k p ↔ (2 : L)^t = 1 ∧ e^t = 1 := by
  have h1 := (Fact.out : p.Prime).one_lt
  have ht : Even t := by
    have h2 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    have h3 : 2 ∣ 5^k*t := by omega
    exact even_iff_two_dvd.mpr (((by decide : Odd (5:ℕ)).pow).coprime_two_left.dvd_of_dvd_mul_left h3)
  have heq : (p-1)/5^k = t := by
    rw [hm, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by positivity)]
  let f := ZMod.castHom (dvd_refl p) L
  have aux (a : ZMod p) : a^t = 1 ↔ (f a)^t = 1 := by
    rw [← map_pow, ← map_one f, f.injective.eq_iff]
  have hh (a : ZMod p) (ha : a^2 = a+1) : a^t = 1 ↔ e^t = 1 := by
    rw [aux]
    exact conjugate_power (by rw [← map_pow, ha, map_add, map_one]) he ht
  dsimp only [test]
  rw [heq, aux 2, map_ofNat]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h a ha => (hh a ha).mpr h⟩
  obtain ⟨ζ,hζ⟩ := exists_root hp
  exact (hh _ (epsilon_sq hζ)).mp (h _ (epsilon_sq hζ))

omit [Fact p.Prime] in
theorem radical_iff {S : Type*} [CommRing S] [IsDomain S]
    {φ : S →ₐ[ℤ] S} {Q : Ideal S} [Q.IsMaximal] [CharP (S ⧸ Q) p] (hf : φ.IsArithFrobAt Q)
    {m t : ℕ} (hp : p = m*t+1) (hm : m ≠ 0)
    {x a : S} (hx : x^m = a) (ha : φ a = a) (hn : Ideal.Quotient.mk Q a ≠ 0) :
    φ x = x ↔ (Ideal.Quotient.mk Q a)^t = 1 := by
  have hn' : (m : S ⧸ Q) ≠ 0 := by
    intro h
    have he := CharP.cast_eq_zero (S ⧸ Q) p
    rw [hp, Nat.cast_add, Nat.cast_mul, h, zero_mul, zero_add, Nat.cast_one] at he
    exact one_ne_zero he
  have hu : Ideal.Quotient.mk Q x ≠ 0 := by
    intro h
    exact hn (by rw [← hx, map_pow, h, zero_pow hm])
  have he := hf.mk_apply x
  rw [card_integer (p := p), hp, pow_succ, pow_mul, ← map_pow, hx] at he
  constructor
  · intro h
    rw [h] at he
    exact mul_right_cancel₀ hu (he.symm.trans (one_mul _).symm)
  · intro h
    apply same_root (Ideal.Quotient.mk Q) hn' hu
    · rw [← map_pow, hx, ha]
    · rw [he, h, one_mul]

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : Gal(E/ℚ)} {x y : E} {e : F}

omit [NumberField E] in
open Polynomial in
private theorem integral {u : E} (hu : u^2 = u + 1) : IsIntegral ℤ u := by
  refine ⟨X^2 - (X + 1), monic_X_pow_sub ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    norm_num
  · simp [hu]

theorem fixes_pair (hf : frob E σ p) (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a)
    (hp : p % 5 = 1) {t : ℕ} (hm : p = 5^k*t+1)
    (hx : x^(5^k) = 2) (hy : y^(5^k) = algebraMap F E e) (he : e^2 = e+1) :
    σ x = x ∧ σ y = y ↔ test k p := by
  obtain ⟨Q,hQ,hc,h⟩ := hf
  have hu := congrArg (algebraMap F E) he
  rw [map_pow, map_add, map_one] at hu
  let u : 𝓞 E := ⟨algebraMap F E e, integral hu⟩
  have hi : IsIntegral ℤ (2 : E) := by simpa using (isIntegral_natCast (R := ℤ) (B := E) 2)
  let a : 𝓞 E := ⟨x, IsIntegral.of_pow (pow_pos (by decide : 0 < 5) k) (hx.symm ▸ hi)⟩
  let b : 𝓞 E := ⟨y, IsIntegral.of_pow (pow_pos (by decide : 0 < 5) k)
    (by rw [hy]; exact integral hu)⟩
  have ha : a^(5^k) = 2 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_ofNat]
    exact hx)
  have hb : b^(5^k) = u := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hy)
  have hu' : u^2 = u+1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_add, map_one]
    exact hu)
  have hd : MulSemiringAction.toAlgHom ℤ (𝓞 E) σ u = u := RingOfIntegers.ext (hσ e)
  have h2 : Ideal.Quotient.mk Q 2 ≠ 0 := by
    have h1 := (Fact.out : p.Prime).one_lt
    rw [map_ofNat]
    simpa using mt (CharP.cast_eq_zero_iff (𝓞 E ⧸ Q) p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  have hv := congrArg (Ideal.Quotient.mk Q) hu'
  rw [map_pow, map_add, map_one] at hv
  have hn : Ideal.Quotient.mk Q u ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by decide : 2 ≠ 0), zero_add] at hv
    exact zero_ne_one hv
  have ht := and_congr (radical_iff h hm (by positivity) ha (map_ofNat _ 2) h2)
    (radical_iff h hm (by positivity) hb hd hn)
  rw [RingOfIntegers.ext_iff, RingOfIntegers.ext_iff, map_ofNat] at ht
  exact ht.trans (test_iff hv hp hm).symm

theorem identity_iff (hf : frob E σ p) (hp : 5 < p) (hk : k ≠ 0) (hkd : k ≤ d+1)
    [IsCyclotomicExtension {5^(d+1)} ℚ F]
    (hx : x^(5^k) = 2) (hy : y^(5^k) = algebraMap F E e) (he : e^2 = e+1)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    σ = 1 ↔ level (d+1) k p := by
  have h5 : ¬ p ∣ 5^(d+1) := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) hp ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  have hb := fixes_base hf h5 F
  have aux (h : 5^(d+1) ∣ p-1) : σ x = x ∧ σ y = y ↔ test k p := by
    obtain ⟨t,ht⟩ := (pow_dvd_pow 5 hkd).trans h
    have ha : 5 ∣ p-1 := (dvd_pow_self 5 hk).trans ⟨t,ht⟩
    exact fixes_pair hf (hb.mpr h) (by omega) (show p = 5^k*t+1 by omega) hx hy he
  constructor
  · intro h
    have hh := hb.mp (by rw [h]; intro a; rfl)
    exact ⟨hh,(aux hh).mp (by rw [h]; exact ⟨rfl,rfl⟩)⟩
  · rintro ⟨hd,ht⟩
    obtain ⟨h1,h2⟩ := (aux hd).mpr ht
    let s : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨σ,hb.mpr hd⟩
    let r : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨1,fun _ => rfl⟩
    exact congrArg Subtype.val (DucciIIIGaloisFiber.ext hg (s := s) (t := r) h1 h2)

theorem density (h : Splitting) (hk : k ≠ 0) (hkd : k ≤ d+1) :
    Has (level (d+1) k) (1 / ((((5:ℕ)^(d+1)).totient : ℝ) * ((5:ℝ)^k)^2)) := by
  apply DucciIIITower.with_fields k (d+1) (by omega)
  intro F E _ _ _ _ _ _ ζ z x y _ hz hx hy hg
  obtain ⟨hgal,hrel,hd⟩ := DucciIIIFiveKummer.extension hkd hz hx hy hg
  have hf := h E
  rw [← Module.finrank_mul_finrank ℚ F E, hd,
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat
      (show 0 < 5^(d+1) by positivity)), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hf
  refine hf.congr 6 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  refine ⟨fun h1 => (identity_iff h1 hp hk hkd hx hy (epsilon_sq hz) hg).mp rfl, fun h1 => ?_⟩
  obtain ⟨σ,hs⟩ := exists_frob E (p := p)
  rwa [← (identity_iff hs hp hk hkd hx hy (epsilon_sq hz) hg).mpr h1]

end DucciIIIFiveSplit
