module
public import Formalizations.Dynamics.Ducci.DucciIIITauCeti
public import Formalizations.Dynamics.Ducci.DucciTailCover

@[expose] public section
noncomputable section
namespace DucciIIGeneral
open DucciIIIChebotarev DucciPrimeDensity IsCyclotomicExtension NumberField
open scoped Pointwise Classical

theorem conjugate {E : Type} [Field E] [NumberField E] {σ : Gal(E/ℚ)}
    {p : ℕ} (hp : p.Prime) (hf : frob E σ p) (g : Gal(E/ℚ)) :
    frob E (g * σ * g⁻¹) p := by
  have : SMulCommClass Gal(E/ℚ) ℤ (𝓞 E) :=
    ⟨fun g n x => map_zsmul (MulSemiringAction.toRingEquiv Gal(E/ℚ) (𝓞 E) g) n x⟩
  obtain ⟨Q,hQ,hc,h⟩ := hf
  have hm : (g • Q).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
  refine ⟨g • Q,hm,?_,IsArithFrobAt.conj h g⟩
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (Ideal.Quotient.mk (g • Q)), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.pointwise_smul_eq_comap, Ideal.mem_comap, map_natCast,
    ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem by_fibers (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (P : ℕ → Prop)
    (N : ℕ) (h : ∀ (σ : Gal(E/ℚ)) (p q : ℕ), Nat.Prime p → Nat.Prime q →
      N ≤ p → N ≤ q → frob E σ p → frob E σ q → (P p ↔ P q)) : ∃ d, Has P d := by
  let S : Set Gal(E/ℚ) := {σ | ∃ p, Nat.Prime p ∧ N ≤ p ∧ frob E σ p ∧ P p}
  have hs : ∀ g σ, σ ∈ S → g * σ * g⁻¹ ∈ S := by
    rintro g σ ⟨p,hp,hn,hf,hP⟩
    exact ⟨p,hp,hn,conjugate hp hf g,hP⟩
  refine ⟨_,(chebotarev_of_tauceti E S hs).congr N fun p hn hp => ?_⟩
  constructor
  · rintro ⟨σ,⟨q,hq,hn',hf,hP⟩,hf'⟩
    exact (h σ q p hq hp hn' hn hf hf').mp hP
  · intro hP
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨σ,hf⟩ := exists_frob E (p := p)
    exact ⟨σ,⟨p,hp,hn,hf,hP⟩,hf⟩

theorem progression (F : Type) [Field F] [NumberField F] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ F] (u : (ZMod m)ˣ) :
    Has (fun p => (p : ZMod m) = u.val) (1 / (m.totient : ℝ)) := by
  have hm := NeZero.pos m
  have := IsCyclotomicExtension.isGalois {m} ℚ F
  have hi := Polynomial.cyclotomic.irreducible_rat hm
  let ζ := zeta m ℚ F
  have hz : IsPrimitiveRoot ζ m := zeta_spec m ℚ F
  let τ := (autEquivPow F hi).symm u
  have hu : τ ζ = ζ^u.val.val := autEquivPow_symm_apply_zeta F hi u
  have hs : ∀ g σ, σ ∈ ({τ} : Set Gal(F/ℚ)) → g * σ * g⁻¹ ∈ ({τ} : Set Gal(F/ℚ)) := by
    intro g σ hσ
    obtain rfl := Set.mem_singleton_iff.mp hσ
    apply Set.mem_singleton_iff.mpr
    apply hz.autToPow_injective ℚ
    rw [map_mul, map_mul, map_inv, mul_comm _ (hz.autToPow ℚ τ), mul_assoc,
      mul_inv_cancel, mul_one]
  have hd := chebotarev_of_tauceti F {τ} hs
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.ncard_singleton,
    Nat.cast_one, IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.finrank F hi] at hd
  refine hd.congr (m+1) fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  have he (σ : Gal(F/ℚ)) (hf : frob F σ p) : σ ζ = ζ^(p : ZMod m).val := by
    rw [on_root hf (Nat.not_dvd_of_pos_of_lt hm hp) hz.pow_eq_one, ZMod.val_natCast,
      hz.eq_orderOf, pow_mod_orderOf]
  constructor
  · intro hf
    apply ZMod.val_injective m
    exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((he τ hf).symm.trans hu)
  · intro heq
    obtain ⟨σ,hf⟩ := exists_frob F (p := p)
    have hσ : σ = τ := cyclo_ext hz (by rw [he σ hf, heq, hu])
    rwa [← hσ]

theorem ap : DucciTailCover.AP := by
  intro m hm u
  have : NeZero m := ⟨hm.ne'⟩
  let F := CyclotomicField m ℚ
  have : IsCyclotomicExtension {m} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  exact progression F m u

end DucciIIGeneral
#print axioms DucciIIGeneral.conjugate
#print axioms DucciIIGeneral.by_fibers
#print axioms DucciIIGeneral.ap
