module
public import Formalizations.Dynamics.Ducci.DucciIIIChebotarev
import Formalizations.Dynamics.Ducci.DucciIIIFiveSplit
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Density of primes congruent to seven modulo eight under a complete splitting hypothesis


## Results and constructions

* `DucciIIIChebotarev.seven`
-/

@[expose] public section
noncomputable section
namespace DucciIIIChebotarev
open DucciPrimeDensity NumberField Polynomial

attribute [local instance] Ideal.Quotient.field

private theorem fixed_sqrt_two {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {σ : Gal(K/ℚ)} (hs : frob K σ p)
    {x : K} (hx : x^2 = 2) : σ x = x ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨Q,hQ,hc,hf⟩ := hs
  let u : 𝓞 K := ⟨x, IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hx]; simpa using (isIntegral_natCast (R := ℤ) (B := K) 2))⟩
  have hu : u^2 = 2 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_ofNat]
    exact hx)
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have hdiv : ¬ p ∣ 2 := fun h => hp ((Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp h).symm
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hdiv
  have hq : Ideal.Quotient.mk Q 2 ≠ 0 := by
    rw [map_ofNat]
    simpa using mt (CharP.cast_eq_zero_iff ((𝓞 K) ⧸ Q) p 2).mp hdiv
  have H := DucciIIIFiveSplit.radical_iff hf (by omega : p = 2*(p/2)+1)
    (by decide) hu (map_ofNat _ 2) hq
  rw [RingOfIntegers.ext_iff, map_ofNat] at H
  let ι := ZMod.castHom (dvd_refl p) ((𝓞 K) ⧸ Q)
  rw [← ZMod.exists_sq_eq_two_iff hp, ZMod.euler_criterion p h2, ← ι.injective.eq_iff,
    map_pow, map_ofNat, map_one]
  exact H

theorem seven (h : Splitting) : Has (fun p => p % 8 = 7) (1/4) := by
  let f : ℚ[X] := X^2 - C 2
  have hi : Irreducible f := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have hh := (Rat.isSquare_iff.mp ((isSquare_iff_exists_sq (2 : ℚ)).mpr ⟨b,hb.symm⟩)).1
    norm_num at hh
    exact Nat.prime_two.not_isSquare hh
  have : Fact (Irreducible f) := ⟨hi⟩
  let K := AdjoinRoot f
  have hd : Module.finrank ℚ K = 2 := by
    rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  have : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  have hr : Has (fun p => p % 8 = 1 ∨ p % 8 = 7) (1/2) := by
    have H := h K
    rw [hd, Nat.cast_ofNat] at H
    refine H.congr 3 fun p hp hp' => ?_
    have : Fact p.Prime := ⟨hp'⟩
    have hx : (AdjoinRoot.root f)^2 = 2 := by
      have hh := (AdjoinRoot.aeval_eq (f := f) f).trans AdjoinRoot.mk_self
      simpa only [f, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] using hh
    constructor
    · intro hs
      exact (fixed_sqrt_two (by omega) hs hx).mp rfl
    · intro hp8
      obtain ⟨σ,hs⟩ := exists_frob K (p := p)
      have hh := (fixed_sqrt_two (by omega) hs hx).mpr hp8
      have he : σ.toAlgHom = (1 : Gal(K/ℚ)).toAlgHom := AdjoinRoot.algHom_ext hh
      have hσ : σ = 1 := AlgEquiv.ext fun a => DFunLike.congr_fun he a
      rwa [← hσ]
  have h1 : Has (fun p => p % 8 = 1) (1/4) := by
    have H := h.progression 8
    rw [show Nat.totient 8 = 4 by decide, Nat.cast_ofNat] at H
    exact H.congr 1 fun p hp _ => by omega
  have hdif := hr.diff h1 (fun _ hp => Or.inl hp)
  rw [show (1/2-1/4 : ℝ) = 1/4 by norm_num] at hdif
  exact hdif.congr 0 fun p _ _ => by omega

end DucciIIIChebotarev
