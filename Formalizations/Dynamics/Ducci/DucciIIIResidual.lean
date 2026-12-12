module
public import Formalizations.Dynamics.Ducci.DucciFrob
public import Formalizations.Dynamics.Ducci.DucciIIIFive
public import Formalizations.Dynamics.Ducci.DucciIIIGaloisFiber
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Residual Frobenius tests and the length-five criterion


## Results and constructions

* `DucciIIIResidual.same_root`
* `DucciIIIResidual.card_integer`
* `DucciIIIResidual.symbol`
* `DucciIIIResidual.five`
* `DucciIIIResidual.fiber`
* `DucciIIIResidual.central`
* `DucciIIIResidual.fixes_quadratic`
* `DucciIIIResidual.layer`
* `DucciIIIResidual.exact_layer`
-/

@[expose] public section
namespace DucciIIIResidual
open DucciRadical DucciIIIFive
attribute [local instance] Ideal.Quotient.field

variable {S : Type*} [CommRing S] [IsDomain S]

theorem same_root {L : Type*} [Field L] (ρ : S →+* L)
    {x y : S} {m : ℕ} (hm : (m : L) ≠ 0) (hn : ρ y ≠ 0)
    (h : x^m = y^m) (he : ρ x = ρ y) : x = y := by
  have hh := geom_sum₂_mul x y m
  rw [h, sub_self, mul_eq_zero] at hh
  rcases hh with hh | hh
  · have H := congrArg ρ hh
    rw [RingHom.map_geom_sum₂, he, geom_sum₂_self, map_zero] at H
    exact (mul_ne_zero hm (pow_ne_zero _ hn) H).elim
  · exact sub_eq_zero.mp hh

omit [IsDomain S] in
theorem card_integer {Q : Ideal S} {p : ℕ} [CharP (S ⧸ Q) p] :
    Nat.card (ℤ ⧸ Q.under ℤ) = p := by
  have he : Q.under ℤ = Ideal.span {(p : ℤ)} := by
    ext z
    rw [Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    simpa using CharP.intCast_eq_zero_iff (S ⧸ Q) p z
  rw [he, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

variable {R : Type*} [CommRing R] [Algebra R S]
    {φ : S →ₐ[R] S} {Q : Ideal S} [Q.IsMaximal] (h : φ.IsArithFrobAt Q)
    {p ℓ k t : ℕ} [CharP (S ⧸ Q) p] (hq : Nat.card (R ⧸ Q.under R) = p)

include h hq in
theorem symbol (hl : ℓ.Prime) (hp : p = ℓ^k*t+1) (ht : ¬ ℓ ∣ t)
    {x a : S} (hx : x^(ℓ^k) = a) (ha : φ a = a) (hn : Ideal.Quotient.mk Q a ≠ 0) :
    φ x = x ↔ ¬ ℓ ∣ orderOf (Ideal.Quotient.mk Q a) := by
  have hm : ((ℓ^k : ℕ) : S ⧸ Q) ≠ 0 := by
    intro hh
    have H := CharP.cast_eq_zero (S ⧸ Q) p
    rw [hp, Nat.cast_add, Nat.cast_mul, hh, zero_mul, zero_add, Nat.cast_one] at H
    exact one_ne_zero H
  have hu : Ideal.Quotient.mk Q x ≠ 0 := by
    intro hh
    apply hn
    rw [← hx, map_pow, hh, zero_pow (pow_ne_zero _ hl.ne_zero)]
  have he := DucciFrob.iterate h 1 x
  rw [Function.iterate_one, pow_one, hq, hp, pow_succ, pow_mul, ← map_pow, hx] at he
  constructor
  · intro H hd
    rw [H] at he
    have hh := mul_right_cancel₀ hu (he.symm.trans (one_mul _).symm)
    exact ht (hd.trans (orderOf_dvd_iff_pow_eq_one.mpr hh))
  · intro H
    have hd : orderOf (Ideal.Quotient.mk Q a) ∣ ℓ^k*t := by
      have hh := DucciFrob.iterate h 1 a
      rw [Function.iterate_one, ha, pow_one, hq, hp, pow_succ] at hh
      exact orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel₀ hn (hh.symm.trans (one_mul _).symm))
    have ht' := ((hl.coprime_iff_not_dvd.mpr H).symm.pow_right k).dvd_of_dvd_mul_left hd
    apply same_root (Ideal.Quotient.mk Q) hm hu
    · rw [← map_pow, hx, ha]
    · rw [he, orderOf_dvd_iff_pow_eq_one.mp ht', one_mul]

open scoped Classical

include h hq in
theorem five [Fact p.Prime] (hk : k ≠ 0) (hp : p = 5^k*t+1) (ht : ¬ 5 ∣ t)
    {x y e : S} (hx : x^(5^k) = 2) (hy : y^(5^k) = e) (he : e^2 = e + 1)
    (hf : φ e = e) :
    (B p 5).ncard = if φ x = x ∧ φ y = y then 5 else 1 := by
  have hd : 5 ∣ 5^k*t := (dvd_pow_self 5 hk).trans (Nat.dvd_mul_right _ _)
  have hc : p % 5 = 1 := by omega
  have h1 := (Fact.out : p.Prime).one_lt
  have hn : ¬ p ∣ 2*5 := by
    rw [(Fact.out : p.Prime).dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  have h2 : Ideal.Quotient.mk Q 2 ≠ 0 := by
    rw [map_ofNat]
    have hh : ¬ p ∣ 2 := fun d => hn (d.trans (Nat.dvd_mul_right 2 5))
    simpa using mt (CharP.cast_eq_zero_iff (S ⧸ Q) p 2).mp hh
  have hu := congrArg (Ideal.Quotient.mk Q) he
  rw [map_pow, map_add, map_one] at hu
  have hv : Ideal.Quotient.mk Q e ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by decide : 2 ≠ 0), zero_add] at hu
    exact zero_ne_one hu
  obtain ⟨ζ,hζ⟩ := exists_root hc
  let f := ZMod.castHom (dvd_refl p) (S ⧸ Q)
  have hz := hζ.map_of_injective f.injective
  have hr := symbol h hq (by decide : Nat.Prime 5) hp ht hx (map_ofNat φ 2) h2
  rw [map_ofNat] at hr
  simpa only [conjugate (epsilon_sq hz) hu, hr, symbol h hq (by decide : Nat.Prime 5) hp ht hy hf hv]
    using card_of_embedding f hn hz

open NumberField Polynomial
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

omit [NumberField E] in
private theorem integral {u : E} (hu : u^2 = u + 1) : IsIntegral ℤ u := by
  refine ⟨X^2 - (X + 1), monic_X_pow_sub ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    norm_num
  · simp [hu]

theorem fiber [Fact p.Prime] {τ : Gal(F/ℚ)} (s : DucciIIIGaloisFiber.Fiber E τ)
    {Q : Ideal (𝓞 E)} [Q.IsMaximal] [CharP ((𝓞 E) ⧸ Q) p] (hf : IsArithFrobAt ℤ s.val Q)
    (hk : k ≠ 0) (hp : p = 5^k*t+1) (ht : ¬ 5 ∣ t)
    {x y : E} {e : F} (hx : x^(5^k) = 2) (hy : y^(5^k) = algebraMap F E e)
    (he : e^2 = e + 1) (hτ : τ e = e) :
    (B p 5).ncard = if s.val x = x ∧ s.val y = y then 5 else 1 := by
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
  have hc : u^2 = u+1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_add,
      map_one]
    exact hu)
  have hd : MulSemiringAction.toAlgHom ℤ (𝓞 E) s.val u = u :=
    RingOfIntegers.ext ((s.property e).trans (congrArg (algebraMap F E) hτ))
  have H := five hf (card_integer (Q := Q) (p := p)) hk hp ht ha hb hc hd
  rw [RingOfIntegers.ext_iff, RingOfIntegers.ext_iff] at H
  exact H

open scoped IsMulCommutative in
theorem central [Normal ℚ F] [IsMulCommutative Gal(F/ℚ)] {τ : Gal(F/ℚ)}
    (s : DucciIIIGaloisFiber.Fiber E τ) {x y : E} {e ζ : F}
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤)
    (hx : x^(5^k) = 2) (hy : y^(5^k) = algebraMap F E e) (he : e^2 = e + 1)
    (hz : IsPrimitiveRoot ζ (5^k)) (hτ : τ ζ = ζ)
    (hs : s.val x = x ∧ s.val y = y) (g : Gal(E/ℚ)) : Commute s.val g := by
  let a : DucciIIIGaloisFiber.Fiber E (τ * g.restrictNormal F) := ⟨s.val * g, fun z => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← g.restrictNormal_commutes, s.property]⟩
  let b : DucciIIIGaloisFiber.Fiber E (τ * g.restrictNormal F) := ⟨g * s.val, fun z => by
    rw [mul_comm τ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, s.property, g.restrictNormal_commutes]⟩
  have fix (w : E) (hw : w^(5^k) = 1) : s.val w = w := by
    obtain ⟨i,_,rfl⟩ := (hz.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one hw
    rw [map_pow, s.property, hτ]
  have same (u : E) (hu : s.val u = u) (hv : (g u)^(5^k) = u^(5^k)) : s.val (g u) = g u := by
    by_cases h0 : u = 0
    · simp [h0]
    have hh := fix (g u / u) (by rw [div_pow, hv, div_self (pow_ne_zero _ h0)])
    rw [map_div₀, hu] at hh
    exact (div_left_inj' h0).mp hh
  suffices a = b from congrArg Subtype.val this
  apply DucciIIIGaloisFiber.ext hg
  · change s.val (g x) = g (s.val x)
    rw [hs.1]
    exact same x hs.1 (by rw [← map_pow, hx, map_ofNat])
  change s.val (g y) = g (s.val y)
  rw [hs.2]
  by_cases hu : (g y)^(5^k) = y^(5^k)
  · exact same y hs.2 hu
  have hu' := congrArg (algebraMap F E) he
  rw [map_pow, map_add, map_one, ← hy] at hu'
  have hv := congrArg g hu'
  simp only [map_pow, map_add, map_one] at hv
  have hw : (g y)^(5^k) * y^(5^k) = -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hu)
    linear_combination y^(5^k) * hv - (g y)^(5^k) * hu'
  have h0 : y ≠ 0 := by
    intro hy0
    simp [hy0] at hu
  have hh := fix (-(g y * y)) (by
    rw [(show Odd (5^k) from (by decide : Odd (5 : ℕ)).pow).neg_pow, mul_pow, hw, neg_neg])
  rw [map_neg, map_mul, hs.2, neg_inj] at hh
  exact mul_right_cancel₀ h0 hh

theorem fixes_quadratic {τ : Gal(F/ℚ)} {ζ e : F} (hk : k ≠ 0)
    (hz : IsPrimitiveRoot ζ (5^k)) (hτ : τ ζ = ζ) (he : e^2 = e + 1) : τ e = e := by
  have hh : 5^k = 5^(k-1)*5 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  let a := epsilon (ζ^(5^(k-1)))
  have ha : a^2 = a+1 := epsilon_sq (hz.pow (pow_pos (by decide) k) hh)
  have hf : τ a = a := by simp only [a, epsilon, map_add, map_one, map_inv₀, map_pow, hτ]
  by_cases h : e = a
  · rw [h, hf]
  have hu : e + a = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination he - ha
  have hv := congrArg τ hu
  rw [map_add, hf, map_one] at hv
  exact add_right_cancel (hv.trans hu.symm)

theorem layer [Fact p.Prime] {τ : Gal(F/ℚ)} (s : DucciIIIGaloisFiber.Fiber E τ)
    {Q : Ideal (𝓞 E)} [Q.IsMaximal] [CharP ((𝓞 E) ⧸ Q) p] (hf : IsArithFrobAt ℤ s.val Q)
    (hk : k ≠ 0) (hp : p = 5^k*t+1) (ht : ¬ 5 ∣ t)
    {ζ : F} (hz : IsPrimitiveRoot ζ (5^(k+1))) :
    τ ζ = ζ^p ∧ τ ζ ≠ ζ ∧ τ (ζ^5) = ζ^5 := by
  have hd : 5 ∣ 5^k*t := (dvd_pow_self 5 hk).trans (Nat.dvd_mul_right _ _)
  have h1 := (Fact.out : p.Prime).one_lt
  have hc : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hn : ((5^(k+1) : ℕ) : 𝓞 E) ∉ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ p]
    exact fun h => hc ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  have hw := (hz.map_of_injective (algebraMap F E).injective).pow_eq_one
  let w : 𝓞 E := ⟨algebraMap F E ζ, IsIntegral.of_pow (pow_pos (by decide : 0 < 5) (k+1))
    (by rw [hw]; exact isIntegral_one)⟩
  have hw' : w^(5^(k+1)) = 1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_one]
    exact hw)
  have h := hf.apply_of_pow_eq_one hw' hn
  rw [card_integer (p := p), RingOfIntegers.ext_iff, RingOfIntegers.coe_eq_algebraMap (w^p),
    map_pow] at h
  have he : τ ζ = ζ^p := by
    apply (algebraMap F E).injective
    rw [← s.property, map_pow]
    exact h
  refine ⟨he, ?_, ?_⟩
  · intro hu
    rw [hu, hp, pow_succ] at he
    have hh := hz.dvd_of_pow_eq_one _ (mul_right_cancel₀ (hz.ne_zero (by positivity))
      (he.symm.trans (one_mul _).symm))
    rw [pow_succ] at hh
    exact ht (Nat.dvd_of_mul_dvd_mul_left (by positivity) hh)
  · have hh := (hz.pow (pow_pos (by decide) _) (pow_succ' 5 k)).pow_eq_one
    rw [map_pow, he, pow_right_comm, hp, pow_succ, pow_mul, hh, one_pow, one_mul]

theorem exact_layer [Fact p.Prime] [IsGalois F E]
    {τ : Gal(F/ℚ)} (s : DucciIIIGaloisFiber.Fiber E τ)
    {Q : Ideal (𝓞 E)} [Q.IsMaximal] [CharP ((𝓞 E) ⧸ Q) p] (hf : IsArithFrobAt ℤ s.val Q)
    (hk : k ≠ 0) (hp : p = 5^k*t+1) (ht : ¬ 5 ∣ t)
    {ζ e : F} (hz : IsPrimitiveRoot ζ (5^(k+1))) (he : e^2 = e+1)
    {x y : E} (hx : x^(5^k) = 2) (hy : y^(5^k) = algebraMap F E e)
    (hd : Module.finrank F E = (5^k)^2)
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    τ ζ = ζ^p ∧ τ ζ ≠ ζ ∧ τ (ζ^5) = ζ^5 ∧
    (B p 5).ncard = (if s.val x = x ∧ s.val y = y then 5 else 1) ∧
    Nat.card (DucciIIIGaloisFiber.Fiber E τ) = (5^k)^2 ∧
    Nat.card {r : DucciIIIGaloisFiber.Fiber E τ // r.val x = x ∧ r.val y = y} = 1 := by
  obtain ⟨hu,hv,hw⟩ := layer s hf hk hp ht hz
  have ha := fixes_quadratic hk (hz.pow (by positivity) (pow_succ' 5 k)) hw he
  refine ⟨hu,hv,hw,fiber s hf hk hp ht hx hy he ha, ?_⟩
  have h2 : x ≠ 0 := by
    intro h0
    simp [h0] at hx
  have h3 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hy
    have hu : e = 0 := (algebraMap F E).injective (hy.symm.trans (map_zero _).symm)
    simp [hu] at he
  exact DucciIIIGaloisFiber.count ⟨s⟩ hd hg h2 h3 (hx.trans (map_ofNat (algebraMap F E) 2).symm)
    hy (map_ofNat τ 2) ha

end DucciIIIResidual
