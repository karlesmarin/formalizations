/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIII

/-!
# Ducci III: lower bound for the density of primes with the full realised shift group

Assume the Chebotarev density theorem in the form `DucciIIIChebotarev.Chebotarev`, let `n ≥ 3`, and
suppose the set of primes `p` not dividing `2 n` with `n` realised shifts has a density `d`. Then
`d` is at least the proportion of units `u` of `ZMod n` whose generated subgroup contains `-1`. The
proof combines the Frobenius criterion for the size of the realised shift group with the
equidistribution of Frobenius elements in the Galois group of the cyclotomic field. The upper bound,
the two limits and the existence of the density are not formalized here.

## Main results

* `ducci3_asym_lower`: under the Chebotarev hypothesis, the density of primes with the full realised shift group is at least the proportion of units whose subgroup contains `-1`

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Theorem `thm:asym`.
-/

@[expose] public section

open scoped Classical

noncomputable section

theorem ducci3_aux_frob_residue {n p : ℕ} [NeZero n]
    (F : Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {n} ℚ F] {σ : Gal(F/ℚ)}
    (hf : DucciIIIChebotarev.frob F σ p) (hpn : ¬ p ∣ n) :
    ((IsCyclotomicExtension.autEquivPow F
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)) σ : (ZMod n)ˣ) : ZMod n) =
      (p : ZMod n) := by
  let ζ := IsCyclotomicExtension.zeta n ℚ F
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ F
  have hpw :
      ζ ^ (((IsCyclotomicExtension.autEquivPow F
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)) σ : (ZMod n)ˣ) : ZMod n).val) =
        ζ ^ p := by
    change ζ ^ (hζ.autToPow ℚ σ : ZMod n).val = ζ ^ p
    rw [hζ.autToPow_spec ℚ σ, DucciIIIChebotarev.on_root hf hpn hζ.pow_eq_one]
  have hmod := (hζ.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp hpw
  rw [← hζ.eq_orderOf] at hmod
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff _ _ n).mpr hmod

theorem ducci3_asym_lower (hC : DucciIIIChebotarev.Chebotarev) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {d : ℝ} (hd : DucciPrimeDensity.Has (DucciIIIDensity.sizeAt n n) d) :
    ((Finset.univ.filter fun u : (ZMod n)ˣ => (-1 : (ZMod n)ˣ) ∈ Subgroup.zpowers u).card : ℝ) /
      (n.totient : ℝ) ≤ d := by
  let F := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  let e : Gal(F/ℚ) ≃* (ZMod n)ˣ := IsCyclotomicExtension.autEquivPow F
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  let A := Finset.univ.filter fun u : (ZMod n)ˣ => (-1 : (ZMod n)ˣ) ∈ Subgroup.zpowers u
  let S : Set Gal(F/ℚ) := e ⁻¹' (A : Set (ZMod n)ˣ)
  have hstable : ∀ g σ, σ ∈ S → g * σ * g⁻¹ ∈ S := by
    intro g σ hσ
    change e (g * σ * g⁻¹) ∈ (A : Set (ZMod n)ˣ)
    have he : e (g * σ * g⁻¹) = e σ := by
      rw [map_mul, map_mul, map_inv, mul_comm (e g) (e σ), mul_assoc,
        mul_inv_cancel, mul_one]
    rw [he]
    exact hσ
  have hcard : S.ncard = A.card := by
    dsimp [S]
    rw [Set.ncard_preimage_of_injective_subset_range e.injective
      (by rw [e.surjective.range_eq]; exact Set.subset_univ _), Set.ncard_coe_finset]
  have htotal : Nat.card Gal(F/ℚ) = n.totient := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hCheb := hC F S hstable
  rw [hcard, htotal] at hCheb
  have htrunc : DucciPrimeDensity.Has
      (fun p => 2 * n < p ∧ ∃ σ ∈ S, DucciIIIChebotarev.frob F σ p)
      ((A.card : ℝ) / (n.totient : ℝ)) := by
    apply hCheb.congr (2 * n + 1)
    intro p hp _
    have hp' : 2 * n < p := by omega
    exact ⟨fun h => ⟨hp', h⟩, fun h => h.2⟩
  apply le_of_tendsto_of_tendsto' htrunc hd
  intro X
  apply DucciIIIDensity.mono ?_ X
  intro p hp h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpbound, σ, hσ, hf⟩ := h
  have hpn : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hσgood : (-1 : (ZMod n)ˣ) ∈ Subgroup.zpowers (e σ) := by
    simpa only [S, Set.mem_preimage, Finset.mem_coe, A, Finset.mem_filter,
      Finset.mem_univ, true_and] using hσ
  obtain ⟨t, ht⟩ := (Submonoid.mem_powers_iff (-1) (e σ)).mp
    (mem_powers_iff_mem_zpowers.mpr hσgood)
  have heval : (e σ : ZMod n) = (p : ZMod n) :=
    ducci3_aux_frob_residue F hf hpn
  have hpow : (p : ZMod n) ^ t = -1 := by
    have hh := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) ht
    simpa only [Units.val_pow_eq_pow_val, Units.coe_neg_one, heval] using hh
  have hdiv : n ∣ p ^ t + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hpow, neg_add_cancel]
  exact ⟨inferInstance, Nat.not_dvd_of_pos_of_lt (by omega) hpbound,
    (DucciIIIFrobenius.criterion hn hdiv).2⟩
