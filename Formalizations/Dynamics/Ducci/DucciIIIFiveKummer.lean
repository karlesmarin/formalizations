module
public import Formalizations.Dynamics.Ducci.DucciIIIResidual
public import Formalizations.Dynamics.Ducci.DucciIIILift
public import Formalizations.Dynamics.Ducci.DucciIIICyclo
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Independence of two and the golden unit in the fifth-power cyclotomic tower


## Results and constructions

* `DucciIIIFiveKummer.frob_eleven`
* `DucciIIIFiveKummer.residue_test`
* `DucciIIIFiveKummer.fixes_fifth`
* `DucciIIIFiveKummer.fixes_radical`
* `DucciIIIFiveKummer.residue_square`
* `DucciIIIFiveKummer.obstruction`
* `DucciIIIFiveKummer.switch_unit`
* `DucciIIIFiveKummer.base`
* `DucciIIIFiveKummer.independent`
* `DucciIIIFiveKummer.extension`
* `DucciIIIFiveKummer.exact_layer`
-/

@[expose] public section
noncomputable section
namespace DucciIIIFiveKummer
open DucciIIICyclo NumberField IsCyclotomicExtension DucciIIIFive DucciIIIKummer DucciIIIResidual
open scoped Classical
attribute [local instance] Ideal.Quotient.field

theorem frob_eleven (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ (Q : Ideal (𝓞 F)) (_ : Q.IsMaximal) (_ : CharP ((𝓞 F) ⧸ Q) 11) (σ : Gal(F/ℚ)),
      IsArithFrobAt ℤ σ Q := by
  let P := Ideal.span {((11 : ℕ) : ℤ)}
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hm : P.IsMaximal := Int.ideal_span_isMaximal_of_prime 11
  obtain ⟨Q,hQ,hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) P
  have hc : CharP ((𝓞 F) ⧸ Q) 11 := by
    apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 11)).mpr
    have hh : ((11 : ℕ) : ℤ) ∈ P := Ideal.subset_span (by simp)
    rw [Ideal.over_def Q P, Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast, map_natCast] at hh
    exact hh
  obtain ⟨σ,hs⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(F/ℚ) Q
  exact ⟨Q,hQ,hc,σ,hs⟩

theorem residue_test {L : Type*} [Field L] [CharP L 11] {e : L} {i j : ℕ}
    (he : e^2 = e+1) (ha : ((2:L)^i * e^j)^2 = 1)
    (hb : ((2:L)^i * (1-e)^j)^2 = 1) : 5 ∣ i ∧ 5 ∣ j := by
  have h11 : (11 : L) = 0 := by simpa using CharP.cast_eq_zero L 11
  have h : (e-4)*(e-8) = 0 := by
    linear_combination he + (3-e) * h11
  have hf : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ρ := ZMod.castHom (dvd_refl 11) L
  have ho : orderOf ((2 : L)^2) = 5 := by
    have hu : orderOf ((2 : ZMod 11)^2) = 5 := orderOf_eq_prime (by decide) (by decide)
    have hq : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hh := orderOf_injective ρ.toMonoidHom ρ.injective ((2 : ZMod 11)^2)
    change orderOf (ρ _) = _ at hh
    rw [map_pow, map_ofNat] at hh
    exact hh.trans hu
  have aux (k : ℕ) (h : ((2:L)^i * ((2:L)^k)^j)^2 = 1) : 5 ∣ i + k*j := by
    rw [← ho, orderOf_dvd_iff_pow_eq_one, pow_right_comm, pow_add, pow_mul]
    exact h
  rcases mul_eq_zero.mp h with he4 | he8
  · have e4 := sub_eq_zero.mp he4
    have e8 : 1-e = 8 := by linear_combination -e4 - h11
    rw [e4, show (4:L) = 2^2 by norm_num] at ha
    rw [e8, show (8:L) = 2^3 by norm_num] at hb
    have := aux 2 ha
    have := aux 3 hb
    omega
  · have e8 := sub_eq_zero.mp he8
    have e4 : 1-e = 4 := by linear_combination -e8 - h11
    rw [e8, show (8:L) = 2^3 by norm_num] at ha
    rw [e4, show (4:L) = 2^2 by norm_num] at hb
    have := aux 3 ha
    have := aux 2 hb
    omega

variable {F : Type*} [Field F] [NumberField F] {z : F}
  {Q : Ideal (𝓞 F)} [Q.IsMaximal] [CharP ((𝓞 F) ⧸ Q) 11]
  {σ : Gal(F/ℚ)}

omit [Q.IsMaximal] in
theorem fixes_fifth (hf : IsArithFrobAt ℤ σ Q) (hz : z^5 = 1) : σ z = z := by
  let w : 𝓞 F := ⟨z, IsIntegral.of_pow (by decide : 0 < 5) (by rw [hz]; exact isIntegral_one)⟩
  have hw : w^5 = 1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_one]
    exact hz)
  have hn : ((5 : ℕ) : 𝓞 F) ∉ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ 11]
    decide
  have h := hf.apply_of_pow_eq_one hw hn
  rw [card_integer (p := 11), show 11 = 5 * 2 + 1 by decide, pow_succ, pow_mul,
    hw, one_pow, one_mul, RingOfIntegers.ext_iff] at h
  exact h

omit [Q.IsMaximal] in
theorem fixes_radical (hf : IsArithFrobAt ℤ σ Q) (κ : Gal(F/ℚ))
    (hκ : ∀ a : F, a^5 = 1 → κ a = a⁻¹) (hcom : ∀ a, κ (σ a) = σ (κ a))
    {c : F} (hs : σ (c^5) = c^5) (hi : κ (c^5) = c^5) : σ c = c := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
  let ratio := σ c / c
  have hl : ratio^5 = 1 := by
    unfold ratio
    rw [div_pow, ← map_pow, hs, div_self (pow_ne_zero _ hc)]
  have he := fixes_fifth hf (z := κ c / c) (by
    rw [div_pow, ← map_pow, hi, div_self (pow_ne_zero _ hc)])
  rw [map_div₀, ← hcom, div_eq_div_iff ((map_ne_zero σ).mpr hc) hc] at he
  have hu : κ ratio = ratio := by
    unfold ratio
    rw [map_div₀, div_eq_div_iff ((map_ne_zero κ).mpr hc) hc, he, mul_comm]
  have hn : ratio ≠ 0 := by intro h; rw [h, zero_pow (by decide : 5 ≠ 0)] at hl; exact zero_ne_one hl
  have hs2 : ratio^2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun t => t * ratio) (hu.symm.trans (hκ _ hl))).trans (inv_mul_cancel₀ hn)
  rw [show 5 = 2*2+1 by decide, pow_succ, pow_mul, hs2, one_pow, one_mul] at hl
  exact (div_eq_one_iff_eq hc).mp hl

theorem residue_square (hf : IsArithFrobAt ℤ σ Q)
    {c : F} (hfix : σ c = c) {a : 𝓞 F} (ha : c^5 = a)
    (hn : Ideal.Quotient.mk Q a ≠ 0) : (Ideal.Quotient.mk Q a)^2 = 1 := by
  let w : 𝓞 F := ⟨c, IsIntegral.of_pow (by decide : 0 < 5) (ha.symm ▸ a.property)⟩
  have hw : w^5 = a := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow]; exact ha)
  have he : MulSemiringAction.toAlgHom ℤ (𝓞 F) σ w = w := RingOfIntegers.ext hfix
  have hh := DucciFrob.iterate hf 1 w
  rw [Function.iterate_one, he, pow_one, card_integer (p := 11), show 11 = 5*2+1 by decide,
    pow_succ, pow_mul, ← map_pow, hw] at hh
  have hw0 : Ideal.Quotient.mk Q w ≠ 0 := by
    intro h
    rw [← hw, map_pow, h, zero_pow (by decide : 5 ≠ 0)] at hn
    exact hn rfl
  exact mul_right_cancel₀ hw0 (hh.symm.trans (one_mul _).symm)

omit [NumberField F] in
open Polynomial in
private theorem integral_unit {e : F} (he : e^2 = e+1) : IsIntegral ℤ e := by
  refine ⟨X^2 - (X + 1), monic_X_pow_sub ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    norm_num
  · simp [he]

theorem obstruction (hf : IsArithFrobAt ℤ σ Q)
    {c e : F} {i j : ℕ} (he : e^2 = e+1) (hc : 2^i*e^j = c^5) (hfix : σ c = c)
    (τ : Gal(F/ℚ)) (hτ : τ e = 1-e) (hcom : σ (τ c) = τ (σ c)) :
    5 ∣ i ∧ 5 ∣ j := by
  let u : 𝓞 F := ⟨e, integral_unit he⟩
  let ρ := Ideal.Quotient.mk Q
  have h2 : (2 : 𝓞 F ⧸ Q) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff (𝓞 F ⧸ Q) 11 2).mp (by decide)
  have hu : u^2 = u+1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_add,
      map_one]; exact he)
  have hev := congrArg ρ hu
  rw [map_pow, map_add, map_one] at hev
  have hn : ρ u ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at hev
    exact zero_ne_one hev
  have hn' : 1 - ρ u ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, one_pow, left_eq_add] at hev
    exact one_ne_zero hev
  have ha : c^5 = ((2^i * u^j : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_pow, map_ofNat]; exact hc.symm
  have hb : (τ c)^5 = ((2^i * (1-u)^j : 𝓞 F) : F) := by
    rw [← map_pow, ← hc, map_mul, map_pow, map_pow, map_ofNat, hτ,
      RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_pow, map_ofNat, map_sub, map_one]
    rfl
  have ha' := residue_square hf hfix ha (by
    rw [map_mul, map_pow, map_pow, map_ofNat]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn))
  have hb' := residue_square hf (hcom.trans (congrArg τ hfix)) hb (by
    rw [map_mul, map_pow, map_pow, map_ofNat, map_sub, map_one]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn'))
  rw [map_mul, map_pow, map_pow, map_ofNat] at ha' hb'
  rw [map_sub, map_one] at hb'
  exact residue_test hev ha' hb'

theorem switch_unit (hz : IsPrimitiveRoot z 5) {τ : Gal(F/ℚ)} (hτ : τ z = z^2) :
    τ (epsilon z) = 1 - epsilon z := by
  have he := epsilon_sq hz
  have hi := mul_inv_cancel₀ (hz.ne_zero (by decide))
  unfold epsilon at *
  rw [map_add, map_add, map_inv₀, map_one, hτ, ← inv_pow]
  linear_combination he - 2*hi

variable {k : ℕ} [hF : IsCyclotomicExtension {5^(k+1)} ℚ F]

include hF in
theorem base (hz : IsPrimitiveRoot z 5) : Independent 5 2 (epsilon z) := by
  have := IsCyclotomicExtension.isGalois {5^(k+1)} ℚ F
  obtain ⟨Q,hQ,h11,σ,hf⟩ := frob_eleven F
  obtain ⟨κ,hκ,hcomm⟩ := conjugation (F := F) (n := 5^(k+1))
  obtain ⟨τ,hτ⟩ := power_aut (F := F) (n := 5^(k+1)) 2
    ((by decide : Nat.Coprime 2 5).pow_right _)
  have hroot (x : F) (hx : x^5 = 1) : x^(5^(k+1)) = 1 := by
    rw [pow_succ', pow_mul, hx, one_pow]
  have hτ' := switch_unit hz (hτ z (hroot _ hz.pow_eq_one))
  have hs : σ (epsilon z) = epsilon z := by
    rw [epsilon, map_add, map_add, map_inv₀, map_one, fixes_fifth hf hz.pow_eq_one]
  have hr : κ (epsilon z) = epsilon z := by
    rw [epsilon, map_add, map_add, map_inv₀, map_one, hκ z (hroot _ hz.pow_eq_one), inv_inv]
    ring
  have hst : σ * τ = τ * σ := by
    apply (zeta_spec (5^(k+1)) ℚ F).autToPow_injective ℚ
    rw [map_mul, map_mul, mul_comm]
  intro i j c h
  have hx : σ c = c := by
    refine fixes_radical hf κ (fun a ha => hκ a (hroot _ ha)) (hcomm σ) ?_ ?_
    · rw [← h, map_mul, map_pow, map_pow, map_ofNat, hs]
    · rw [← h, map_mul, map_pow, map_pow, map_ofNat, hr]
  exact obstruction hf (epsilon_sq hz) h hx τ hτ' (congrArg (fun g : Gal(F/ℚ) => g c) hst)

include hF in
theorem independent (hz : IsPrimitiveRoot z 5) : Independent (5^k) 2 (epsilon z) := by
  have h := (zeta_spec (5^(k+1)) ℚ F).pow (by positivity) (pow_succ' 5 k)
  exact (base (k := k) hz).pow h

include hF in
theorem extension {l : ℕ} (hl : l ≤ k+1)
    {E : Type*} [Field E] [NumberField E] [Algebra F E] {x y : E}
    (hz : IsPrimitiveRoot z 5) (hx : x^(5^l) = 2)
    (hy : y^(5^l) = algebraMap F E (epsilon z))
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    IsGalois ℚ E ∧ IsGalois F E ∧ Module.finrank F E = (5^l)^2 := by
  have := IsCyclotomicExtension.isGalois {5^(k+1)} ℚ F
  obtain ⟨i,hi⟩ := pow_dvd_pow 5 hl
  have hζ := (zeta_spec (5^(k+1)) ℚ F).pow (by positivity) (hi.trans (Nat.mul_comm _ _))
  have he := epsilon_sq hz
  have := DucciIIIKummer.normal ((by decide : Odd (5:ℕ)).pow) hζ hx hy he hg
  have hx' := hx.trans (map_ofNat (algebraMap F E) 2).symm
  have h0 : x ≠ 0 := by intro h; simp [h] at hx
  have h1 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hy
    have hu := (algebraMap F E).injective (hy.symm.trans (map_zero _).symm)
    simp [hu] at he
  exact ⟨IsGalois.mk, (finite_galois hζ hx' hy hg).2,
    degree hζ hx' hy h0 h1 ((base (k := k) hz).pow hζ) hg⟩

include hF in
theorem exact_layer {p : ℕ} [Fact p.Prime] (hk : k ≠ 0) {t : ℕ} (hp : p = 5^k*t+1) (ht : ¬ 5 ∣ t)
    {E : Type*} [Field E] [NumberField E] [Algebra F E] {x y : E}
    (hz : IsPrimitiveRoot z 5) (hx : x^(5^k) = 2)
    (hy : y^(5^k) = algebraMap F E (epsilon z))
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤)
    {τ : Gal(F/ℚ)} (s : DucciIIIGaloisFiber.Fiber E τ)
    {P : Ideal (𝓞 E)} [P.IsMaximal] [CharP ((𝓞 E) ⧸ P) p] (hf : IsArithFrobAt ℤ s.val P) :
    (DucciRadical.B p 5).ncard = (if s.val x = x ∧ s.val y = y then 5 else 1) ∧
    Nat.card (DucciIIIGaloisFiber.Fiber E τ) = (5^k)^2 ∧
    Nat.card {r : DucciIIIGaloisFiber.Fiber E τ // r.val x = x ∧ r.val y = y} = 1 := by
  obtain ⟨-,hgal,hd⟩ := extension (k := k) (Nat.le_succ k) hz hx hy hg
  exact (DucciIIIResidual.exact_layer s hf hk hp ht (zeta_spec (5^(k+1)) ℚ F)
    (epsilon_sq hz) hx hy hd hg).2.2.2

end DucciIIIFiveKummer
