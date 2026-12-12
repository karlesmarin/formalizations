module
public import Formalizations.Dynamics.Ducci.DucciIIIResidual
public import Formalizations.Dynamics.Ducci.DucciPrimeDensity
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Complete splitting and progression densities under Frobenius density hypotheses


## Results and constructions

* `DucciIIIChebotarev.Chebotarev.splitting`
* `DucciIIIChebotarev.exists_frob`
* `DucciIIIChebotarev.on_root`
* `DucciIIIChebotarev.fixes_root`
* `DucciIIIChebotarev.cyclo_ext`
* `DucciIIIChebotarev.fixes_base`
* `DucciIIIChebotarev.cyclotomic`
* `DucciIIIChebotarev.Splitting.progression`
-/

@[expose] public section
noncomputable section
namespace DucciIIIChebotarev
open NumberField DucciPrimeDensity IsCyclotomicExtension
open scoped Classical

/-- Se usa el Frobenius aritmético. Las excepciones ramificadas son finitas. -/
def frob (E : Type) [Field E] [NumberField E] (σ : Gal(E/ℚ)) (p : ℕ) :=
  ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ CharP ((𝓞 E) ⧸ Q) p ∧ IsArithFrobAt ℤ σ Q

def Chebotarev : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (S : Set Gal(E/ℚ)),
    (∀ g σ, σ ∈ S → g * σ * g⁻¹ ∈ S) →
      Has (fun p => ∃ σ ∈ S, frob E σ p) ((S.ncard : ℝ) / Nat.card Gal(E/ℚ))

/-- Basta esta entrada analítica más débil para el cálculo en longitud cinco. -/
def Splitting : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    Has (frob E 1) (1 / (Module.finrank ℚ E : ℝ))

theorem Chebotarev.splitting (h : Chebotarev) : Splitting := by
  intro E _ _ _
  simpa only [Set.mem_singleton_iff, exists_eq_left, Set.ncard_singleton,
    Nat.cast_one, IsGalois.card_aut_eq_finrank] using
    h E {1} (by intro g σ hσ; simp only [Set.mem_singleton_iff] at *; simp [hσ])

theorem exists_frob (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    {p : ℕ} [Fact p.Prime] : ∃ σ : Gal(E/ℚ), frob E σ p := by
  let P := Ideal.span {(p : ℤ)}
  have hm : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q,hQ,hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
  have hc : CharP ((𝓞 E) ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    have hh : (p : ℤ) ∈ P := Ideal.subset_span (by simp)
    rw [Ideal.over_def Q P, Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast, map_natCast] at hh
    exact hh
  obtain ⟨σ,hs⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(E/ℚ) Q
  exact ⟨σ,Q,hQ,hc,hs⟩

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] {n : ℕ} [NeZero n]
  {σ : Gal(E/ℚ)}

omit [Fact p.Prime] in
theorem on_root (h : frob E σ p) (hp : ¬ p ∣ n) {ζ : E} (hζ : ζ^n = 1) :
    σ ζ = ζ^p := by
  obtain ⟨Q,hQ,hC,hf⟩ := h
  let w : 𝓞 E := ⟨ζ, IsIntegral.of_pow (NeZero.pos n) (by rw [hζ]; exact isIntegral_one)⟩
  have hw : w^n = 1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_one]
    exact hζ)
  have hn : (n : 𝓞 E) ∉ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ p]
    exact hp
  have hh := hf.apply_of_pow_eq_one hw hn
  rw [DucciIIIResidual.card_integer (p := p), RingOfIntegers.ext_iff,
    RingOfIntegers.coe_eq_algebraMap (w^p), map_pow] at hh
  exact hh

theorem fixes_root (h : frob E σ p) (hp : ¬ p ∣ n) {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    σ ζ = ζ ↔ n ∣ p-1 := by
  have hp0 := (Fact.out : p.Prime).pos
  rw [on_root h hp hζ.pow_eq_one, ← hζ.pow_eq_one_iff_dvd]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hp0, pow_succ]
  exact ⟨fun h => mul_right_cancel₀ (hζ.ne_zero (NeZero.ne n)) (h.trans (one_mul _).symm),
    fun h => by rw [h, one_mul]⟩

omit [Fact p.Prime] in
theorem cyclo_ext {F : Type*} [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
    {ζ : F} (hζ : IsPrimitiveRoot ζ n) {g r : Gal(F/ℚ)} (he : g ζ = r ζ) : g = r := by
  apply hζ.autToPow_injective ℚ
  apply Units.ext
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hζ.autToPow_spec ℚ g, hζ.autToPow_spec ℚ r, he]

theorem fixes_base (h : frob E σ p) (hp : ¬ p ∣ n)
    (F : Type*) [Field F] [NumberField F] [Algebra F E] [IsCyclotomicExtension {n} ℚ F] :
    (∀ x : F, σ (algebraMap F E x) = algebraMap F E x) ↔ n ∣ p-1 := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  have hz := zeta_spec n ℚ F
  rw [← fixes_root h hp (hz.map_of_injective (algebraMap F E).injective)]
  refine ⟨fun hh => hh _, fun hh x => ?_⟩
  have he : σ.restrictNormal F = 1 := by
    apply cyclo_ext hz
    apply (algebraMap F E).injective
    rw [σ.restrictNormal_commutes, hh]
    rfl
  rw [← σ.restrictNormal_commutes, he]
  rfl

theorem cyclotomic [IsCyclotomicExtension {n} ℚ E] (hp : ¬ p ∣ n) :
    frob E 1 p ↔ n ∣ p-1 := by
  have := IsCyclotomicExtension.isGalois {n} ℚ E
  have hz := zeta_spec n ℚ E
  refine ⟨fun h => (fixes_root h hp hz).mp rfl, fun hn => ?_⟩
  obtain ⟨σ,hs⟩ := exists_frob E (p := p)
  have he : σ = 1 := cyclo_ext hz ((fixes_root hs hp hz).mpr hn)
  rwa [← he]

theorem Splitting.progression (h : Splitting) (n : ℕ) [NeZero n] :
    Has (fun p => n ∣ p-1) (1 / (n.totient : ℝ)) := by
  let F := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  have he := h F
  rw [IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))] at he
  refine he.congr (n+1) fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  exact cyclotomic (E := F) (Nat.not_dvd_of_pos_of_lt (NeZero.pos n) hp)

end DucciIIIChebotarev
