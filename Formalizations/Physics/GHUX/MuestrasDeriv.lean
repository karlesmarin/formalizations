/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasBridge
public import Formalizations.Physics.GHUX.MuestrasCompact
public import Formalizations.Physics.GHUX.MuestrasDerivE
public import Formalizations.Physics.GHUX.MuestrasLip
public import Formalizations.Physics.GHUX.MuestrasParity

/-!
# H2 of T12: `DerivBound` (GHU X)

The derivatives `∂ₓᵏ G`, `k = 1..8`, on `x ∈ [0,1]` are Lipschitz in `(γ, hh^T)` on the subbox:
* joint regularity and explicit formula: `Ek_contDiffAt`, `iteratedDeriv_Gfun_eq_Ek`
  (`MuestrasDerivE`);
* parity `G(α,β) = G(-α,-β)`: `Gfun_even` (`MuestrasParity`);
* bounds of `Lγ` and of the Hessian in `h` by compactness: `lip_abstract` (`MuestrasCompact`);
* passage from `h` to `hh^T` with the geometry of the quadrant: `lipschitz_of_even_conv`
  (`MuestrasLip`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open GHUX.Spectral Set
open scoped ContDiff

noncomputable section

/-- Compact set `Γ` of the five parameters `γ` of the subbox. -/
def GammaSet (mmin : ℝ) : Set (Fin 5 → ℝ) :=
  Set.pi univ fun i => Icc (![500, 2 / 5, 1 / 10, 1 / 5, max 0 mmin] i)
    (![5000, 6 / 5, 2 / 5, 1 / 2, 1 / 25] i)

/-- Rectangle of `h = (α, β)`. -/
def HSet : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 5000) ×ˢ Icc (0 : ℝ) (1 / 100000)

theorem pOf_gammaVec (p : Parameters) : pOf (gammaVec p) (p.a, p.b) = p := rfl

theorem gammaVec_mem {mmin : ℝ} {p : Parameters} (hp : p ∈ SubBox mmin) :
    gammaVec p ∈ GammaSet mmin := by
  obtain ⟨hb, hm⟩ := hp
  intro i _
  fin_cases i
  · exact hb.f
  · exact hb.t
  · exact hb.q
  · exact hb.r
  · exact ⟨max_le hb.m.1 hm, hb.m.2⟩

theorem mem_HSet {mmin : ℝ} {p : Parameters} (hp : p ∈ SubBox mmin) :
    ((p.a, p.b) : ℝ × ℝ) ∈ HSet := by
  obtain ⟨hb, -⟩ := hp
  refine ⟨⟨hb.a.1, ?_⟩, ⟨hb.b.1, ?_⟩⟩
  · simpa using hb.a.2
  · simpa using hb.b.2

theorem two_le_inf : (2 : WithTop ℕ∞) ≤ ∞ :=
  (by norm_num : (2 : WithTop ℕ∞) ≤ 8).trans eight_le_inf

theorem deriv_bound_k (mmin : ℝ) (k : ℕ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ p ∈ SubBox mmin, ∀ q ∈ SubBox mmin, ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv k (Gfun p) t - iteratedDeriv k (Gfun q) t| ≤ ρ * paramDist p q := by
  have hΓ : IsCompact (GammaSet mmin) := isCompact_univ_pi fun i => isCompact_Icc
  have hΓc : Convex ℝ (GammaSet mmin) := convex_pi fun i _ => convex_Icc _ _
  have hZ : IsCompact HSet := isCompact_Icc.prod isCompact_Icc
  have hZc : Convex ℝ HSet := (convex_Icc _ _).prod (convex_Icc _ _)
  have hZ0 : ((0 : ℝ × ℝ)) ∈ HSet := ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hg : ∀ u ∈ (GammaSet mmin ×ˢ HSet) ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (Ek k) u :=
    fun u hu => (Ek_contDiffAt k u hu.2.1).of_le two_le_inf
  obtain ⟨Lγ, Lg, hLγ, hLg, hA, hC, hB⟩ := lip_abstract hΓ hΓc hZ hZc hZ0 hI hg
  refine ⟨Lγ + Real.sqrt 2 * Lg, by positivity, ?_⟩
  intro p hp q hq t ht
  let Φ : Parameters → ℝ := fun p => iteratedDeriv k (Gfun p) t
  have hrep : ∀ p : Parameters, Φ p = Ek k ((gammaVec p, (p.a, p.b)), t) := fun p => by
    have := iteratedDeriv_Gfun_eq_Ek (gammaVec p, (p.a, p.b)) k ht.1
    rw [pOf_gammaVec] at this
    exact this
  have hrep' : ∀ (q : Parameters) (w : ℝ × ℝ),
      Φ { q with a := w.1, b := w.2 } = Ek k ((gammaVec q, w), t) := fun q w => hrep _
  have hS : ∀ p ∈ SubBox mmin, ∀ q ∈ SubBox mmin,
      ({ q with a := p.a, b := p.b } : Parameters) ∈ SubBox mmin := fun p hp q hq =>
    ⟨⟨hq.1.f, hq.1.t, hq.1.q, hq.1.r, hq.1.m, hp.1.a, hp.1.b⟩, hq.2⟩
  have hnn : ∀ p ∈ SubBox mmin, 0 ≤ p.a ∧ 0 ≤ p.b := fun p hp => ⟨hp.1.a.1, hp.1.b.1⟩
  have key := lipschitz_of_even_conv (Φ := Φ) (S := SubBox mmin) (Z := HSet) hZc hZ0 hLγ hLg hS
    (fun p hp => mem_HSet hp) hnn
    (fun p => by
      show iteratedDeriv k (Gfun (pneg p)) t = iteratedDeriv k (Gfun p) t
      rw [show Gfun (pneg p) = Gfun p from funext (Gfun_even p)])
    (fun p hp q hq hab hbb => by
      rw [hrep, hrep, hab, hbb]
      refine (hA _ (gammaVec_mem hp) _ (gammaVec_mem hq) _ (mem_HSet hq) t ht).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hLγ
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      exact Finset.single_le_sum (f := fun i => (gammaVec p i - gammaVec q i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i))
    (fun q hq z hz => by
      have e : (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) =
          fun w : ℝ × ℝ => Ek k ((gammaVec q, w), t) := funext fun w => hrep' q w
      rw [e]
      exact hC _ (gammaVec_mem hq) t ht z hz)
    (fun q hq z hz => by
      have e : (fun w : ℝ × ℝ => Φ { q with a := w.1, b := w.2 }) =
          fun w : ℝ × ℝ => Ek k ((gammaVec q, w), t) := funext fun w => hrep' q w
      rw [e]
      exact hB _ (gammaVec_mem hq) t ht z hz)
    hp hq
  exact key

theorem derivBound (mmin : ℝ) : DerivBound mmin := by
  choose ρ hρ0 hρ using deriv_bound_k mmin
  refine ⟨∑ k ∈ Finset.range 9, ρ k, 1, Finset.sum_nonneg fun k _ => hρ0 k, one_pos, ?_⟩
  intro p hp q hq j t ht
  have ht0 : 0 ≤ t := ht.1
  have hle : (((j.val + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast le_top
  have hcp : ContDiffAt ℝ (j.val + 1 : ℕ) (Gfun p) t :=
    (Gfun_contDiffAt p ht0).of_le hle
  have hcq : ContDiffAt ℝ (j.val + 1 : ℕ) (Gfun q) t :=
    (Gfun_contDiffAt q ht0).of_le hle
  rw [iteratedDeriv_fun_sub hcp hcq]
  refine (hρ (j.val + 1) p hp q hq t ⟨ht0, ht.2⟩).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (paramDist_nonneg p q)
  exact Finset.single_le_sum (f := ρ) (fun k _ => hρ0 k)
    (Finset.mem_range.mpr (by omega))

/-- `th:muestras` only with the premises H3 (`ActivaInverse`), H4 (`SevenPair`) and H5 (seven
readings): H1 and H2 are proved. -/
theorem th_muestras_of_H3_H4_H5 {mmin : ℝ} (hA : ActivaInverse mmin) (hP : SevenPair mmin)
    (seven : ∃ S₁ : ℝ, ∀ D : Design 7 S₁, ¬ Set.InjOn (readingsW D.win) (SubBox mmin)) :
    ThMuestras mmin :=
  th_muestras_of_matrix_premises hA (derivBound mmin) hP seven

end

end GHUX.Muestras
