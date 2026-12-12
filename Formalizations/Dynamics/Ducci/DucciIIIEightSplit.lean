module
public import Formalizations.Dynamics.Ducci.DucciIIIEightTower
public import Formalizations.Dynamics.Ducci.DucciIIIEightSize
public import Formalizations.Dynamics.Ducci.DucciIIIFiveSplit
import Mathlib.Tactic.LinearCombination

/-!
# Complete splitting tests and conditional densities for the length-eight tower


## Results and constructions

* `DucciIIIEightSplit.power_test`
* `DucciIIIEightSplit.square_test`
* `DucciIIIEightSplit.fixes_pair`
* `DucciIIIEightSplit.identity_iff`
* `DucciIIIEightSplit.density`
* `DucciIIIEightSplit.bound`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightSplit
open DucciIIIChebotarev DucciIIIEightTower DucciIIIEightSize DucciPrimeDensity
open NumberField IsCyclotomicExtension
attribute [local instance] Ideal.Quotient.field

def level (d a b p : ℕ) :=
  2^d ∣ p-1 ∧ r p + a < (p-1).factorization 2 ∧ peak p + b < (p-1).factorization 2

theorem power_test {L : Type*} [Field L] {c : L} {N t a : ℕ} (hn : N ≠ 0)
    (ht : N = 2^(a+1)*t) (hc : c^N = 1) :
    c^t = 1 ↔ (orderOf c).factorization 2 + a < N.factorization 2 := by
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hc
  have h0 := ne_zero_of_dvd_ne_zero hn hd
  have hm : 2^(a+1) ∣ N := ⟨t,ht⟩
  have hq : t = N / 2^(a+1) := by
    conv_rhs => rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
  rw [← orderOf_dvd_iff_pow_eq_one, hq, Nat.dvd_div_iff_mul_dvd hm,
    ← Nat.factorization_le_iff_dvd (mul_ne_zero (by positivity) h0) hn,
    Nat.factorization_mul (by positivity) h0]
  constructor
  · intro h
    have hh := h 2
    rw [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two] at hh
    omega
  · intro h l
    rw [Finsupp.add_apply]
    by_cases h2 : l = 2
    · rw [h2, Nat.factorization_pow_self Nat.prime_two]
      omega
    · rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne h2, zero_add]
      exact (Nat.factorization_le_iff_dvd h0 hn).mpr hd l

variable {p a b d : ℕ}

theorem square_test {S : Type*} [CommRing S] [IsDomain S] {Q : Ideal S} [Q.IsMaximal]
    [CharP (S ⧸ Q) p] (hp : 2 < p) {φ : S →ₐ[ℤ] S} (hf : φ.IsArithFrobAt Q)
    {x A : S} (hx : x^(2^a) = A) (ha : φ A = A) (hn : Ideal.Quotient.mk Q A ≠ 0)
    (hd : 2^(a+1) ∣ p-1) :
    φ x = x ↔ (orderOf ((Ideal.Quotient.mk Q A)^2)).factorization 2 + a <
      (p-1).factorization 2 := by
  obtain ⟨t,ht⟩ := hd
  have he : p = 2^a*(2*t)+1 := by rw [← mul_assoc, ← pow_succ]; omega
  have ho : (Ideal.Quotient.mk Q A)^(p-1) = 1 := by
    have h := hf.mk_apply A
    rw [ha, DucciIIIResidual.card_integer (p := p)] at h
    apply mul_right_cancel₀ hn
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), ← h, one_mul]
  have hc : ((Ideal.Quotient.mk Q A)^2)^(p-1) = 1 := by
    rw [pow_right_comm, ho, one_pow]
  rw [DucciIIIFiveSplit.radical_iff hf he (by positivity) hx ha hn,
    ← power_test (by omega : p-1 ≠ 0) ht hc, pow_mul]

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : Gal(E/ℚ)} {x y : E} {z : F} [Fact p.Prime]

theorem fixes_pair (hf : frob E σ p) (hσ : ∀ c : F, σ (algebraMap F E c) = algebraMap F E c)
    (hp : 2 < p) (hb : b ≤ a) (hm : 2^(a+1) ∣ p-1) (hz : IsPrimitiveRoot z 16)
    (hx : x^(2^a) = algebraMap F E (v z)) (hy : y^(2^b) = algebraMap F E (u z)) :
    σ x = x ∧ σ y = y ↔
      r p + a < (p-1).factorization 2 ∧ peak p + b < (p-1).factorization 2 := by
  obtain ⟨Q,hQ,hc,h⟩ := hf
  obtain ⟨h0,h1⟩ := DucciIIIEightKummer.traces hz
  have hv : (algebraMap F E (v z))^2 = 2 := by
    rw [← map_pow, show (v z)^2 = 2 from h0, map_ofNat]
  have hu : (algebraMap F E (u z))^2 = 2 + algebraMap F E (v z) := by
    rw [← map_pow, show (u z)^2 = 2 + v z from h1, map_add, map_ofNat]
  have hi : IsIntegral ℤ (2 : E) := by simpa using (isIntegral_natCast (R := ℤ) (B := E) 2)
  have hiv := IsIntegral.of_pow (x := algebraMap F E (v z)) (by decide : 0 < 2)
    (R := ℤ) (by rw [hv]; exact hi)
  have hiu := IsIntegral.of_pow (x := algebraMap F E (u z)) (by decide : 0 < 2)
    (R := ℤ) (by rw [hu]; exact hi.add hiv)
  let V : 𝓞 E := ⟨algebraMap F E (v z), hiv⟩
  let U : 𝓞 E := ⟨algebraMap F E (u z), hiu⟩
  let X : 𝓞 E := ⟨x, IsIntegral.of_pow (Nat.two_pow_pos a) (by rw [hx]; exact hiv)⟩
  let Y : 𝓞 E := ⟨y, IsIntegral.of_pow (Nat.two_pow_pos b) (by rw [hy]; exact hiu)⟩
  have hX : X^(2^a) = V := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hx)
  have hY : Y^(2^b) = U := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hy)
  have hV : V^2 = 2 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_ofNat]
    exact hv)
  have hU : U^2 = 2 + V := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_add,
      map_ofNat]
    exact hu)
  have hV' := congrArg (Ideal.Quotient.mk Q) hV
  have hU' := congrArg (Ideal.Quotient.mk Q) hU
  rw [map_pow, map_ofNat] at hV'
  rw [map_pow, map_add, map_ofNat] at hU'
  have h2 : (2 : 𝓞 E ⧸ Q) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff (𝓞 E ⧸ Q) p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
  have hnV : Ideal.Quotient.mk Q V ≠ 0 := by
    intro he
    exact h2 (by rw [← hV', he, zero_pow (by decide : 2 ≠ 0)])
  have hnU : Ideal.Quotient.mk Q U ≠ 0 := by
    intro he
    apply h2
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hU'
    linear_combination hV' + (Ideal.Quotient.mk Q V - 2) * hU'
  have hfV : MulSemiringAction.toAlgHom ℤ (𝓞 E) σ V = V := RingOfIntegers.ext (hσ (v z))
  have hfU : MulSemiringAction.toAlgHom ℤ (𝓞 E) σ U = U := RingOfIntegers.ext (hσ (u z))
  have ht := and_congr (square_test hp h hX hfV hnV hm)
    (square_test hp h hY hfU hnU ((pow_dvd_pow 2 (Nat.succ_le_succ hb)).trans hm))
  rw [RingOfIntegers.ext_iff, RingOfIntegers.ext_iff, hV', hU'] at ht
  let f := ZMod.castHom (dvd_refl p) (𝓞 E ⧸ Q)
  have he : orderOf (f 2) = orderOf (2 : ZMod p) :=
    orderOf_injective f.toMonoidHom f.injective _
  rw [map_ofNat] at he
  rw [he] at ht
  refine ht.trans ?_
  rw [peak_root (by omega : p ≠ 2) hV', r]
  omega

theorem identity_iff (hf : frob E σ p) (hp : 2 < p) (hb : b ≤ a) (ha : a < d)
    [IsCyclotomicExtension {2^d} ℚ F]
    (hz : IsPrimitiveRoot z 16) (hx : x^(2^a) = algebraMap F E (v z))
    (hy : y^(2^b) = algebraMap F E (u z))
    (hg : IntermediateField.adjoin F ({x,y} : Set E) = ⊤) :
    σ = 1 ↔ level d a b p := by
  have hn : ¬ p ∣ 2^d := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  have hc := fixes_base hf hn F
  have aux (h : 2^d ∣ p-1) := fixes_pair hf (hc.mpr h) hp hb
    ((pow_dvd_pow 2 ha).trans h) hz hx hy
  constructor
  · intro h
    have hh := hc.mp (by rw [h]; intro c; rfl)
    exact ⟨hh,(aux hh).mp (by rw [h]; exact ⟨rfl,rfl⟩)⟩
  · rintro ⟨hd,ht⟩
    obtain ⟨h1,h2⟩ := (aux hd).mpr ht
    let s : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨σ,hc.mpr hd⟩
    let w : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨1,fun _ => rfl⟩
    exact congrArg Subtype.val (DucciIIIGaloisFiber.ext hg (s := s) (t := w) h1 h2)

theorem density (h : Splitting) (hd : 4 ≤ d) (hb : b ≤ a) (ha : a < d) :
    Has (level d a b) (1 / ((2:ℝ)^(d-1)*(2^a*2^b))) := by
  apply with_fields a b d hd
  intro F E _ _ _ _ _ _ z x y hz hx hy hg
  obtain ⟨hgal,hdeg⟩ := extension hd hb ha hz hx hy hg
  have hf := h E
  simp only [hdeg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hf
  refine hf.congr 3 fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  refine ⟨fun h1 => (identity_iff h1 hp hb ha hz hx hy hg).mp rfl, fun h1 => ?_⟩
  obtain ⟨σ,hs⟩ := exists_frob E (p := p)
  rwa [← (identity_iff hs hp hb ha hz hx hy hg).mpr h1]

theorem bound (hp : 2 < p) (hd : 4 ≤ d) (hm : 2^d ∣ p-1) :
    peak p < (p-1).factorization 2 := by
  let K := CyclotomicField (2^d) ℚ
  have : IsCyclotomicExtension {2^d} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  let w := zeta (2^d) ℚ K ^ (2^(d-4) : ℕ)
  have hz : IsPrimitiveRoot w 16 := DucciIIIEightKummer.sixteen hd
  have := IsCyclotomicExtension.isGalois {2^d} ℚ K
  obtain ⟨σ,hσ⟩ := exists_frob K (p := p)
  have hn : ¬ p ∣ 2^d := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  have hc := (fixes_base hσ hn K).mpr hm
  have ht := fixes_pair (a := 0) (b := 0) (x := v w) (y := u w) hσ hc hp le_rfl
    ((pow_dvd_pow 2 (show 0+1 ≤ d by omega)).trans hm) hz (by simp) (by simp)
  exact (ht.mp ⟨hc (v w),hc (u w)⟩).2

end DucciIIIEightSplit
