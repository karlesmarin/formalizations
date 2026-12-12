module
public import Formalizations.Dynamics.Ducci.DucciIIIChebotarev
public import Formalizations.Dynamics.Ducci.DucciIIIFiveDistribution
public import Formalizations.Dynamics.Ducci.DucciIIIEightDistribution
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplitsCompletely
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver

@[expose] public section
noncomputable section
open IsDedekindDomain NumberField Filter
open scoped Topology
namespace DucciIIIChebotarev

private def ratPred (S : Set (HeightOneSpectrum (𝓞 ℚ))) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hp⟩ ∈ S

private theorem ratCount (S : Set (HeightOneSpectrum (𝓞 ℚ))) (X : ℕ) :
    TauCeti.primeCount ℚ S (X : ℝ) = DucciPrimeDensity.count (ratPred S) (X+1) := by
  classical
  rw [TauCeti.primeCount_eq_card, DucciPrimeDensity.count, Nat.count_eq_card_filter_range]
  have h : ((TauCeti.primesLE ℚ (X : ℝ)).filter (· ∈ S)).image
      (fun v => Ideal.absNorm v.asIdeal) =
      (Finset.range (X+1)).filter (fun p => p.Prime ∧ ratPred S p) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨v, ⟨hv, hvS⟩, rfl⟩
      have hvle : Ideal.absNorm v.asIdeal ≤ X := (TauCeti.mem_normLE_natCast (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal)).mp hv
      have hp := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
      refine ⟨Nat.lt_succ_of_le hvle, hp, hp, ?_⟩
      have he : (⟨Ideal.absNorm v.asIdeal, hp⟩ : Nat.Primes) =
          Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v :=
        Subtype.ext (Rat.HeightOneSpectrum.absNorm_asIdeal v)
      rw [he, Equiv.symm_apply_apply]
      exact hvS
    · rintro ⟨hpX, _, hp, hvS⟩
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hp⟩
      have hn : Ideal.absNorm v.asIdeal = p := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact congrArg (fun q : Nat.Primes => q.val)
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp⟩)
      exact ⟨v, ⟨(TauCeti.mem_normLE_natCast (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal)).mpr (hn ▸ Nat.le_of_lt_succ hpX), hvS⟩, hn⟩
  rw [← h, Finset.card_image_of_injective _ Rat.HeightOneSpectrum.absNorm_asIdeal_injective]

private theorem ratDensity {S : Set (HeightOneSpectrum (𝓞 ℚ))} {δ : ℝ}
    (h : NumberField.Set.HasNaturalDensity S δ) : DucciPrimeDensity.Has (ratPred S) δ := by
  rw [NumberField.Set.hasNaturalDensity_def] at h
  have hn := h.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  unfold DucciPrimeDensity.Has DucciPrimeDensity.freq
  refine hn.congr' (Eventually.of_forall fun X => ?_)
  change (TauCeti.primeCount ℚ S (X : ℝ) : ℝ) / TauCeti.primeCount ℚ Set.univ (X : ℝ) = _
  rw [ratCount, TauCeti.primeCount_rat_univ, Nat.floor_natCast]

open NumberField.Chebotarev

private theorem pointwise (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (σ : Gal(E/ℚ))
    (p : ℕ) (hp : p ≥ (NumberField.discr E).natAbs + 1) (hp' : p.Prime) :
    ratPred (frobeniusPrimeSet ℚ E (ConjClasses.mk σ)) p ↔ frob E σ p := by
  let S := frobeniusPrimeSet ℚ E (ConjClasses.mk σ)
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hp'⟩
  have hn : Ideal.absNorm v.asIdeal = p := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg (fun q : Nat.Primes => q.val)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp'⟩)
  have hlo (Q : Ideal (𝓞 E)) :
      Q.LiesOver v.asIdeal ↔ Q.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [← hn]
    exact ⟨fun h => by let := h; exact Rat.HeightOneSpectrum.liesOver_span_absNorm v Q,
      fun h => by let := h; exact Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v Q⟩
  have hpd : ¬ (p : ℤ) ∣ NumberField.discr E := by
    intro hdvd
    have hh : p ∣ (NumberField.discr E).natAbs := Int.natCast_dvd.mp hdvd
    have hh' := Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)) hh
    omega
  have hu := (NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E)
    (Nat.prime_iff_prime_int.mp hp')).mp hpd
  have hv : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
    apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
    intro Q _ hQ
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact hu.ramificationIdx_eq_one ((hlo Q).mp hQ)
  have hmem : ratPred S p ↔ v ∈ S := ⟨fun ⟨_,h⟩ => h, fun h => ⟨hp',h⟩⟩
  rw [hmem]
  change v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ E (ConjClasses.mk σ) ↔ frob E σ p
  rw [NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_exists_isArithFrobAt hv]
  constructor
  · rintro ⟨Q,hQ⟩
    have : Q.val.LiesOver (Ideal.span {(p : ℤ)}) := (hlo Q.val).mp Q.property.2
    exact ⟨Q.val, Q.property.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.val),
      Q.val.charP_quotient_of_liesOver_span_int p,
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ _).mp hQ⟩
  · rintro ⟨Q,hQ,hc,hf⟩
    have hQZ : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
      apply (Ideal.liesOver_iff _ _).mpr
      ext z
      rw [Ideal.mem_span_singleton, Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa using (CharP.intCast_eq_zero_iff ((𝓞 E) ⧸ Q) p z).symm
    exact ⟨⟨Q,hQ.isPrime,(hlo Q).mpr hQZ⟩,
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ _).mpr hf⟩

theorem chebotarev_of_tauceti : Chebotarev := by
  classical
  intro E _ _ _ S stable
  let T := (Set.toFinite (ConjClasses.mk '' S)).toFinset
  let F := frobeniusPrimeSet ℚ E
  let D := fun C : ConjClasses Gal(E/ℚ) =>
    (Nat.card C.carrier : ℝ) / Nat.card Gal(E/ℚ)
  have hmk (σ : Gal(E/ℚ)) : ConjClasses.mk σ ∈ T ↔ σ ∈ S := by
    unfold T
    rw [Set.Finite.mem_toFinset, Set.mem_image]
    constructor
    · rintro ⟨τ,hτ,he⟩
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
      exact hg ▸ stable g τ hτ
    · exact fun h => ⟨σ,h,rfl⟩
  let B := fun C : ConjClasses Gal(E/ℚ) => (Set.toFinite C.carrier).toFinset
  have hb (C : ConjClasses Gal(E/ℚ)) (σ : Gal(E/ℚ)) : σ ∈ B C ↔ ConjClasses.mk σ = C := by
    simp only [B, Set.Finite.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq]
  have hu : T.biUnion B = (Set.toFinite S).toFinset := by
    ext σ
    simp only [Finset.mem_biUnion, hb, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨C,hC,he⟩ => (hmk σ).mp (he.symm ▸ hC), fun h => ⟨_,(hmk σ).mpr h,rfl⟩⟩
  have hd : (T : Set (ConjClasses Gal(E/ℚ))).PairwiseDisjoint B := by
    intro C _ C' _ hn
    exact Finset.disjoint_left.mpr fun σ h h' => hn ((hb C σ |>.mp h).symm.trans ((hb C' σ).mp h'))
  have hc : S.ncard = ∑ C ∈ T, Nat.card C.carrier := by
    rw [Set.ncard_eq_toFinset_card, ← hu, Finset.card_biUnion hd]
    exact Finset.sum_congr rfl fun C _ => by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card]
  have hf : (T : Set (ConjClasses Gal(E/ℚ))).PairwiseDisjoint F :=
    fun _ _ _ _ h => disjoint_frobeniusPrimeSet h
  have H := NumberField.Set.hasNaturalDensity_biUnion_finset (s := T) (f := F) (d := D)
    (fun C _ => hasNaturalDensity_frobeniusPrimeSet ℚ E C) hf
  rw [hc, Nat.cast_sum, Finset.sum_div]
  refine (ratDensity H).congr ((NumberField.discr E).natAbs + 1) fun p hp hp' => ?_
  constructor
  · rintro ⟨_,hv⟩
    obtain ⟨C,hC,hv'⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨σ,rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨σ,(hmk σ).mp hC,(pointwise E σ p hp hp').mp ⟨hp',hv'⟩⟩
  · rintro ⟨σ,hσ,hfrob⟩
    obtain ⟨_,hv⟩ := (pointwise E σ p hp hp').mpr hfrob
    exact ⟨hp', Set.mem_iUnion₂.mpr ⟨_,(hmk σ).mpr hσ,hv⟩⟩

theorem splitting_of_tauceti : Splitting := chebotarev_of_tauceti.splitting

open DucciIIIDensity DucciSmallDensity DucciPrimeDensity
theorem five_unconditional : triple 5 (47/62) 0 (15/62) :=
  DucciIIIFiveDistribution.distribution splitting_of_tauceti

theorem eight_unconditional : triple 8 (113/448) (15/448) (5/7) :=
  DucciIIIEightDistribution.distribution splitting_of_tauceti

end DucciIIIChebotarev
#print axioms DucciIIIChebotarev.chebotarev_of_tauceti
#print axioms DucciIIIChebotarev.splitting_of_tauceti
#print axioms DucciIIIChebotarev.five_unconditional
#print axioms DucciIIIChebotarev.eight_unconditional
