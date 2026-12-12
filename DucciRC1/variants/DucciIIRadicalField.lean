module
public import Formalizations.Dynamics.Ducci.DucciIIIResidual
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.FieldTheory.SplittingField.Construction

@[expose] public section
noncomputable section
namespace DucciIIGeneral
open NumberField Polynomial

theorem primitive_mod {S : Type*} [CommRing S] [IsDomain S]
    {Q : Ideal S} [Q.IsMaximal] {n p : ℕ} [CharP (S ⧸ Q) p]
    (hp : ¬ p ∣ n) {z : S} (hz : IsPrimitiveRoot z n) :
    IsPrimitiveRoot (Ideal.Quotient.mk Q z) n := by
  let := Ideal.Quotient.field Q
  refine ⟨by rw [← map_pow, hz.pow_eq_one, map_one], fun k hk => ?_⟩
  apply hz.dvd_of_pow_eq_one
  exact DucciIIIResidual.same_root (Ideal.Quotient.mk Q)
    (mt (CharP.cast_eq_zero_iff (S ⧸ Q) p n).mp hp)
    (by rw [map_one]; exact one_ne_zero)
    (by rw [pow_right_comm, hz.pow_eq_one, one_pow, one_pow])
    (by rw [map_pow, hk, map_one])

theorem with_field {n L : ℕ} (hn : 0 < n) (hL : 0 < L) {P : Prop}
    (h : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (ζ z : 𝓞 E),
      IsPrimitiveRoot ζ (n*L) → IsPrimitiveRoot z n →
      (∀ j : ℕ, ∃ x : 𝓞 E, x^L = 1+z^j) → P) : P := by
  have hnL := Nat.mul_pos hn hL
  let f : ℚ[X] := cyclotomic (n*L) ℚ * ((X^L - 1)^n - 1)
  let E := f.SplittingField
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : Normal ℚ E := Normal.of_isSplittingField f
  let : IsGalois ℚ E := IsGalois.mk
  have hs : (cyclotomic (n*L) E * ((X^L - 1)^n - 1)).Splits := by
    simpa only [f, Polynomial.map_mul, map_cyclotomic, Polynomial.map_sub, Polynomial.map_pow,
      map_X, Polynomial.map_one] using SplittingField.splits f
  have hg : ((X^L - 1)^n - 1 : E[X]) ≠ 0 := by
    intro he
    have hh := congrArg natDegree (sub_eq_zero.mp he)
    have hdeg : (X^L - 1 : E[X]).natDegree = L := by
      simpa using natDegree_X_pow_sub_C (n := L) (1 : E)
    rw [natDegree_pow, hdeg, natDegree_one] at hh
    exact hnL.ne' hh
  have h0 := mul_ne_zero (cyclotomic_ne_zero (n*L) E) hg
  have hs' := hs.of_dvd h0 (dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := hs'.exists_eval_eq_zero (by
    rw [degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hnL).ne')
  have : NeZero ((n*L : ℕ) : E) := ⟨Nat.cast_ne_zero.mpr hnL.ne'⟩
  have hw' : IsPrimitiveRoot w (n*L) := isRoot_cyclotomic_iff.mp hw
  let ζ : 𝓞 E := ⟨w, hw'.isIntegral hnL⟩
  have hζ : IsPrimitiveRoot ζ (n*L) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 E) E) hw' RingOfIntegers.coe_injective
  let z := ζ^L
  have hz : IsPrimitiveRoot z n := hζ.pow hnL (Nat.mul_comm n L)
  apply h E ζ z hζ hz
  intro j
  let u := algebraMap (𝓞 E) E z
  have hu : (u^j)^n = 1 := by
    rw [pow_right_comm, show u^n = 1 from (hz.map_of_injective RingOfIntegers.coe_injective).pow_eq_one,
      one_pow]
  have hd : (X^L - C (1+u^j)) ∣ ((X^L - 1)^n - 1) := by
    have ht := sub_dvd_pow_sub_pow (X^L - 1) (C (u^j)) n
    rw [← C_pow, hu, map_one, sub_sub] at ht
    simpa only [map_add, map_one] using ht
  have ht := hs.of_dvd h0 (dvd_mul_of_dvd_right hd _)
  obtain ⟨x,hx⟩ := ht.exists_eval_eq_zero (by
    rw [degree_eq_natDegree (monic_X_pow_sub_C _ hL.ne').ne_zero, natDegree_X_pow_sub_C]
    exact_mod_cast hL.ne')
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  have hi : IsIntegral ℤ u := z.property
  have hi' : IsIntegral ℤ x := IsIntegral.of_pow hL (by rw [hx]; exact isIntegral_one.add (hi.pow j))
  let X' : 𝓞 E := ⟨x,hi'⟩
  refine ⟨X', ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow, map_add, map_one, map_pow]
  exact hx

end DucciIIGeneral
#print axioms DucciIIGeneral.primitive_mod
#print axioms DucciIIGeneral.with_field
