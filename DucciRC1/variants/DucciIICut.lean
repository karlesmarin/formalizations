module
public import Formalizations.Dynamics.Ducci.DucciIIITauCeti
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section
namespace DucciIISmall
open DucciIIIChebotarev DucciPrimeDensity
open NumberField IsCyclotomicExtension IntermediateField Polynomial
attribute [local instance] Ideal.Quotient.field

variable {n m p : ℕ}

/-- The two simultaneous splitting conditions for roots of unity and one radical. -/
def cut (n m p : ℕ) := n ∣ p-1 ∧ (2 : ZMod p)^((p-1)/m) = 1

theorem fixes_two {E : Type} [Field E] [NumberField E] {σ : Gal(E/ℚ)}
    [Fact p.Prime] (hf : frob E σ p) (hp : 2 < p)
    (hm : m ∣ p-1) {x : E} (hx : x^m = 2) :
    σ x = x ↔ (2 : ZMod p)^((p-1)/m) = 1 := by
  obtain ⟨Q,hQ,hc,h⟩ := hf
  have hm0 := ne_zero_of_dvd_ne_zero (show p-1 ≠ 0 by omega) hm
  have he : p = m*((p-1)/m)+1 := by rw [Nat.mul_div_cancel' hm]; omega
  have hi : IsIntegral ℤ (2 : E) := by simpa using (isIntegral_natCast (R := ℤ) (B := E) 2)
  let a : 𝓞 E := ⟨x, IsIntegral.of_pow (Nat.pos_of_ne_zero hm0) (by rwa [hx])⟩
  have ha : a^m = 2 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_ofNat]
    exact hx)
  have h2 : Ideal.Quotient.mk Q 2 ≠ 0 := by
    rw [map_ofNat]
    simpa using mt (CharP.cast_eq_zero_iff (𝓞 E ⧸ Q) p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
  have heq := DucciIIIFiveSplit.radical_iff h he hm0 ha (map_ofNat _ 2) h2
  rw [RingOfIntegers.ext_iff, map_ofNat] at heq
  let f := ZMod.castHom (dvd_refl p) (𝓞 E ⧸ Q)
  refine heq.trans ?_
  rw [← f.injective.eq_iff (a := (2 : ZMod p)^((p-1)/m)), map_pow, map_ofNat, map_one]

theorem cut_density [NeZero n] (h : Splitting) (hn : m ∣ n) {k : ℕ} (hk : k ∣ m)
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
    {v : F} (hv : v^(m/k) = 2) (hir : Irreducible (X^k - C v)) :
    Has (cut n m) (1 / ((n.totient:ℝ)*k)) := by
  have hm := ne_zero_of_dvd_ne_zero (NeZero.ne n) hn
  have hk0 := ne_zero_of_dvd_ne_zero hm hk
  let L := AlgebraicClosure F
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L v) (Nat.pos_of_ne_zero hk0)
  let E := F⟮x⟯
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have he : Module.finrank F E = k := by
    rw [show E = F⟮x⟯ from rfl, adjoin.finrank hi,
      ← minpoly.eq_of_irreducible_of_monic hir (by simp [hx] : aeval x (X^k - C v) = 0)
        (monic_X_pow_sub_C _ hk0), natDegree_X_pow_sub_C]
  have : FiniteDimensional F E := adjoin.finiteDimensional hi
  have : NumberField E := NumberField.of_module_finite F E
  let y : E := ⟨x, subset_adjoin F _ (by simp)⟩
  have hy : y^m = 2 := by
    apply E.val.injective
    rw [map_pow, map_ofNat, ← Nat.mul_div_cancel' hk, pow_mul]
    change (x^k)^(m/k) = 2
    rw [hx, ← map_pow, hv, map_ofNat]
  have hg : adjoin F ({y} : Set E) = ⊤ := by
    apply lift_injective E
    rw [lift_adjoin, lift_top, Set.image_singleton]
  let g : ℚ[X] := X^m - C 2
  have hs : IsSplittingField F E (g.map (algebraMap ℚ F)) := by
    apply isSplittingField_iff_intermediateField.mpr
    have hu := (zeta_spec n ℚ F).map_of_injective (algebraMap F E).injective
    obtain ⟨i,hi'⟩ := hn
    have hz := hu.pow (NeZero.pos n) (hi'.trans (Nat.mul_comm _ _))
    simp only [g, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      map_ofNat (algebraMap ℚ F) 2, map_ofNat (algebraMap F E) 2]
    constructor
    · exact X_pow_sub_C_splits_of_isPrimitiveRoot hz hy
    · rw [eq_top_iff, ← hg]
      apply IntermediateField.adjoin.mono
      intro z h
      rw [mem_rootSet_of_ne (monic_X_pow_sub_C _ hm).ne_zero]
      obtain rfl := Set.mem_singleton_iff.mp h
      simp [hy, map_ofNat]
  have := splitting_field_cyclotomic n ℚ F
  have := IsSplittingField.mul (K := F) E (cyclotomic n ℚ) g (cyclotomic_ne_zero _ _)
    (monic_X_pow_sub_C _ hm).ne_zero
  have := Normal.of_isSplittingField (cyclotomic n ℚ * g) (E := E)
  have : IsGalois ℚ E := IsGalois.mk
  have hd := h E
  rw [← Module.finrank_mul_finrank ℚ F E, he,
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)),
    Nat.cast_mul] at hd
  refine hd.congr (n+3) fun p hp hp' => ?_
  have : Fact p.Prime := ⟨hp'⟩
  have hp0 : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt (NeZero.pos n) (by omega)
  constructor
  · intro hf
    have hh := (fixes_base hf hp0 F).mp (fun _ => rfl)
    exact ⟨hh,(fixes_two hf (by omega) (hn.trans hh) hy).mp rfl⟩
  · rintro ⟨hh,ht⟩
    obtain ⟨σ,hf⟩ := exists_frob E (p := p)
    have hσ := (fixes_base hf hp0 F).mpr hh
    have hh' := (fixes_two hf (by omega) (hn.trans hh) hy).mpr ht
    let s : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨σ,hσ⟩
    let w : DucciIIIGaloisFiber.Fiber E (1 : Gal(F/ℚ)) := ⟨1,fun _ => rfl⟩
    have hg' : adjoin F ({y,y} : Set E) = ⊤ := by simpa using hg
    have heq : σ = 1 := congrArg Subtype.val
      (DucciIIIGaloisFiber.ext hg' (s := s) (t := w) hh' hh')
    rwa [← heq]

end DucciIISmall
#print axioms DucciIISmall.fixes_two
#print axioms DucciIISmall.cut_density
