/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.FreeOrbitFloor
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# A time floor for leaving the Gaussian states of `L²(ℝ)`

In the interaction picture of the free (linear plus quadratic) part, the state `ψ` solves
`ψ' = -i A(t) ψ` with `A(t)` symmetric and `‖A(t) v‖ ≤ J ‖v‖`; for a circuit with a cosine potential
`J` is the Josephson energy, whatever the drive. The laboratory state at time `T` is `G ψ(T)`, with
`G` the free propagator, an isometry that maps Gaussian states to Gaussian states. Preparing an odd
state from a Gaussian state, with overlap at least `1 - e`, takes `J T ≥ π/4 - arccos (1 - e)`. The
passage to the interaction picture, that the free propagator preserves Gaussian states, and that the
cosine term is bounded by `J` are hypotheses. The ground state of such a circuit is not exactly
Gaussian, so the floor does not apply to it as stated. The state is differentiable in time, so
instantaneous kicks are not covered.

## Main results

* `QSL.GaussianFloor.fsAngle_le_of_lipschitz`: A unit curve of speed at most `J` turns by at most `J T`
* `QSL.GaussianFloor.Interaction.fsAngle_le`: speed limit in the interaction picture, any dimension
* `QSL.GaussianFloor.pi_div_four_sub_le_time`: floor for any free set and involution, with a bounded interaction, any dimension
* `QSL.GaussianFloor.parity_gauss`: for `g x = exp (-a x² + b x)` with `re a > 0` (not normalised), `∫ conj (g x) g (-x) dx = √(π / (2 re a)) · exp (-(im b)² / (2 re a))`
* `QSL.GaussianFloor.parity_nonneg`: gaussian states have nonnegative parity
* `QSL.GaussianFloor.gaussian_floor`: time floor for leaving the Gaussian states, for any odd target and any drive

## References

* K. Beauchard, J.-M. Coron, H. Teismann, *Minimal time for the bilinear control of Schrödinger
  equations*, Syst. Control Lett. 71 (2014) 1–6 (a minimal time for Gaussian initial states).
-/

@[expose] public section

noncomputable section

open QSL.Qudit QSL.FreeOrbit MeasureTheory Filter Topology Complex

namespace QSL.GaussianFloor

section Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **A unit curve of speed at most `J` turns by at most `J T`.** -/
theorem fsAngle_le_of_lipschitz {ψ : ℝ → E} {J T : ℝ} (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (h1 : ∀ t ∈ Set.Icc 0 T, ‖ψ t‖ = 1)
    (hL : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖ψ t - ψ s‖ ≤ J * |t - s|) :
    fsAngle (ψ 0) (ψ T) ≤ J * T := by
  have hbound : ∀ N : ℕ, 0 < N → J * T / N < 2 →
      fsAngle (ψ 0) (ψ T) ≤ J * T / Real.sqrt (1 - (J * T / N) ^ 2 / 4) := by
    intro N hN hc2
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set c := J * T / N with hc
    have hc0 : 0 ≤ c := by positivity
    have hmem : ∀ m : ℕ, m ≤ N → (m : ℝ) * (T / N) ∈ Set.Icc 0 T := by
      intro m hm
      have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
      refine ⟨by positivity, ?_⟩
      calc (m : ℝ) * (T / N) ≤ N * (T / N) := by gcongr
        _ = T := by field_simp
    have htel : ∀ m : ℕ, m ≤ N →
        fsAngle (ψ 0) (ψ (m * (T / N))) ≤ m * Real.arccos (1 - c ^ 2 / 2) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [fsAngle_self (h1 0 ⟨le_rfl, hT⟩)]
      | succ m ih =>
        intro hm
        have hm0 := hmem m (by omega)
        have hm1 := hmem (m + 1) hm
        have t := fsAngle_le_fsAngle_add_fsAngle (h1 0 ⟨le_rfl, hT⟩) (h1 _ hm0) (h1 _ hm1)
        have hs : fsAngle (ψ (m * (T / N))) (ψ ((m + 1 : ℕ) * (T / N))) ≤
            Real.arccos (1 - c ^ 2 / 2) := by
          refine fsAngle_le_of_norm_sub_le (h1 _ hm0) (h1 _ hm1) ?_
          rw [norm_sub_rev]
          refine (hL _ hm0 _ hm1).trans (le_of_eq ?_)
          have : ((m + 1 : ℕ) : ℝ) * (T / N) - m * (T / N) = T / N := by push_cast; ring
          rw [this, abs_of_nonneg (by positivity), hc]
          ring
        have := ih (by omega)
        push_cast at *
        linarith
    have h := htel N le_rfl
    have e : (N : ℝ) * (T / N) = T := by field_simp
    rw [e] at h
    refine h.trans ?_
    calc (N : ℝ) * Real.arccos (1 - c ^ 2 / 2) ≤ N * (c / Real.sqrt (1 - c ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (arccos_one_sub_le hc0 hc2) hNr.le
      _ = J * T / Real.sqrt (1 - c ^ 2 / 4) := by rw [hc]; field_simp
  have h0 : Tendsto (fun N : ℕ => J * T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun N : ℕ => J * T / Real.sqrt (1 - (J * T / N) ^ 2 / 4)) atTop
      (𝓝 (J * T / Real.sqrt (1 - 0 ^ 2 / 4))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.sub ((h0.pow 2).div_const 4)).sqrt)
      (by norm_num)
  have e : J * T / Real.sqrt (1 - 0 ^ 2 / 4) = J * T := by norm_num
  rw [e] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [h0.eventually (gt_mem_nhds two_pos), eventually_gt_atTop 0] with N hN2 hN0
  exact hbound N hN0 hN2

/-- The interaction-picture equation with a bounded symmetric generator. -/
structure Interaction (J T : ℝ) (A : ℝ → E → E) (ψ : ℝ → E) : Prop where
  symm : ∀ t u v, inner ℂ (A t u) v = inner ℂ u (A t v)
  bound : ∀ t v, ‖A t v‖ ≤ J * ‖v‖
  deriv : ∀ t, HasDerivAt ψ (-(I • A t (ψ t))) t
  init : ‖ψ 0‖ = 1

theorem Interaction.norm_eq_one {J T : ℝ} {A : ℝ → E → E} {ψ : ℝ → E}
    (h : Interaction J T A ψ) (t : ℝ) : ‖ψ t‖ = 1 := by
  have hd : ∀ s, HasDerivAt (fun r => inner ℂ (ψ r) (ψ r)) 0 s := by
    intro s
    have := (h.deriv s).inner ℂ (h.deriv s)
    convert this using 1
    rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, h.symm]
    simp
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h3 : ((‖ψ t‖ : ℂ)) ^ 2 = ((‖ψ 0‖ : ℂ)) ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K] using hc
  have h4 : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by exact_mod_cast h3
  rw [h.init, one_pow] at h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4

/-- **Speed limit in the interaction picture**, any dimension. -/
theorem Interaction.fsAngle_le {J T : ℝ} {A : ℝ → E → E} {ψ : ℝ → E}
    (h : Interaction J T A ψ) (hJ : 0 ≤ J) (hT : 0 ≤ T) : fsAngle (ψ 0) (ψ T) ≤ J * T := by
  refine fsAngle_le_of_lipschitz hJ hT (fun t _ => h.norm_eq_one t) fun s _ t _ => ?_
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (s := Set.univ) (C := J)
    (fun x _ => (h.deriv x).hasDerivWithinAt)
    (fun x _ => by
      rw [norm_neg, norm_smul, norm_I, one_mul]
      simpa [h.norm_eq_one x] using h.bound x (ψ x))
    convex_univ (Set.mem_univ s) (Set.mem_univ t)
  simpa [Real.norm_eq_abs] using this

/-- **Floor for any free set and involution, with a bounded interaction, any dimension.** -/
theorem pi_div_four_sub_le_time (F : Set E) (hF : ∀ g ∈ F, ‖g‖ = 1) (S : E →ₗ[ℂ] E)
    (hS : ∀ u v, inner ℂ (S u) v = inner ℂ u (S v)) (hS2 : ∀ u, S (S u) = u)
    (hpos : ∀ g ∈ F, 0 ≤ (inner ℂ g (S g)).re)
    {J T : ℝ} (hJ : 0 ≤ J) (hT : 0 ≤ T) {A : ℝ → E → E} {ψ : ℝ → E} (h : Interaction J T A ψ)
    (h0 : ψ 0 ∈ F) (G : E →ₗᵢ[ℂ] E) (hG : ∀ g ∈ F, G g ∈ F) {t : E} (ht : ‖t‖ = 1)
    (hodd : S t = -t) {e : ℝ} (he : 1 - e ≤ ‖inner ℂ t (G (ψ T))‖) :
    Real.pi / 4 - Real.arccos (1 - e) ≤ J * T := by
  have hg := hG _ h0
  have hGT : ‖G (ψ T)‖ = 1 := by rw [G.norm_map, h.norm_eq_one]
  have h3 := fsAngle_le_fsAngle_add_fsAngle ht hGT (hF _ hg)
  have h4 : fsAngle t (G (ψ T)) ≤ Real.arccos (1 - e) := Real.arccos_le_arccos he
  have h5 : fsAngle (G (ψ T)) (G (ψ 0)) = fsAngle (ψ 0) (ψ T) := by
    rw [fsAngle, G.inner_map_map, norm_inner_symm, fsAngle]
  have h6 : Real.pi / 4 ≤ fsAngle t (G (ψ 0)) := by
    rw [← arccos_inv_sqrt_two]
    refine Real.arccos_le_arccos ?_
    rw [← Real.sqrt_inv]
    exact Real.le_sqrt_of_sq_le
      (by simpa using norm_inner_sq_le_half S hS hS2 ht (hF _ hg) hodd (hpos _ hg))
  have h7 := h.fsAngle_le hJ hT
  linarith

end Curve

section Gaussian

/-- The Gaussian `x ↦ exp (-a x² + b x)`. -/
def gauss (a b : ℂ) (x : ℝ) : ℂ := cexp (-a * x ^ 2 + b * x)

/-- **Parity of a Gaussian** `exp (-a x² + b x)`: `√(π / (2 re a)) · exp (-(im b)² / (2 re a))`. -/
theorem parity_gauss {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    ∫ x : ℝ, star (gauss a b x) * gauss a b (-x) =
      ((Real.sqrt (Real.pi / (2 * a.re)) * Real.exp (-b.im ^ 2 / (2 * a.re)) : ℝ) : ℂ) := by
  have e : ∀ x : ℝ, star (gauss a b x) * gauss a b (-x) =
      cexp ((-(2 * a.re) : ℝ) * (x : ℂ) ^ 2 + (-(2 * b.im) * I) * x + 0) := by
    intro x
    unfold gauss
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [pow_two] <;> ring
  simp only [e]
  rw [integral_cexp_quadratic (by simpa using ha)]
  have h1 : ((Real.pi : ℂ) / -((-(2 * a.re) : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (Real.pi / (2 * a.re)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    simp
  have h2 : (0 : ℂ) - (-(2 * b.im) * I) ^ 2 / (4 * ((-(2 * a.re) : ℝ) : ℂ))
      = ((-b.im ^ 2 / (2 * a.re) : ℝ) : ℂ) := by
    have : (a.re : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    field_simp
    rw [I_sq]
    ring
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- `L²(ℝ)`. -/
abbrev H := Lp ℂ 2 (volume : Measure ℝ)

/-- The parity `(P v) x = v (-x)` on `L²(ℝ)`. -/
def parity : H →ₗ[ℂ] H :=
  (Lp.compMeasurePreservingₗ ℂ (fun x : ℝ => -x) (Measure.measurePreserving_neg volume))

lemma parity_coe (v : H) : parity v =ᵐ[volume] fun x => v (-x) :=
  Lp.coeFn_compMeasurePreserving v (Measure.measurePreserving_neg volume)

lemma parity_symm (u v : H) : inner ℂ (parity u) v = inner ℂ u (parity v) := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, inner ℂ (parity u x) (v x) = ∫ x, inner ℂ (u (-x)) (v x) :=
    integral_congr_ae ((parity_coe u).mono fun x hx => by simp only [hx])
  have h2 : ∫ x, inner ℂ (u x) (parity v x) = ∫ x, inner ℂ (u x) (v (-x)) :=
    integral_congr_ae ((parity_coe v).mono fun x hx => by simp only [hx])
  rw [h1, h2, ← integral_neg_eq_self]
  simp

lemma parity_parity (u : H) : parity (parity u) = u := by
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (parity_coe u)
  filter_upwards [parity_coe (parity u), h] with x h1 h2
  rw [h1, h2, neg_neg]

/-- The pure Gaussian states of `L²(ℝ)`. -/
def gaussian : Set H :=
  {v | ‖v‖ = 1 ∧ ∃ (a b c : ℂ), 0 < a.re ∧ v =ᵐ[volume] fun x => c * gauss a b x}

/-- **Gaussian states have nonnegative parity.** -/
theorem parity_nonneg {v : H} (hv : v ∈ gaussian) : 0 ≤ (inner ℂ v (parity v)).re := by
  obtain ⟨_, a, b, c, ha, h⟩ := hv
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
  have e : inner ℂ v (parity v)
      = ((‖c‖ ^ 2 : ℝ) : ℂ) * ∫ x : ℝ, star (gauss a b x) * gauss a b (-x) := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [parity_coe v, h, hn] with x h1 h2 h3
    have hc : ((‖c‖ ^ 2 : ℝ) : ℂ) = star c * c := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [h1, h2, h3, hc, RCLike.inner_apply, starRingEnd_apply, star_mul']
    ring
  rw [e, parity_gauss ha, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- **Time floor for leaving the Gaussian states**, for any odd target and any drive. -/
theorem gaussian_floor {J T : ℝ} (hJ : 0 ≤ J) (hT : 0 ≤ T) {A : ℝ → H → H} {ψ : ℝ → H}
    (h : Interaction J T A ψ) (h0 : ψ 0 ∈ gaussian) (G : H →ₗᵢ[ℂ] H)
    (hG : ∀ g ∈ gaussian, G g ∈ gaussian) {t : H} (ht : ‖t‖ = 1) (hodd : parity t = -t)
    {e : ℝ} (he : 1 - e ≤ ‖inner ℂ t (G (ψ T))‖) :
    Real.pi / 4 - Real.arccos (1 - e) ≤ J * T :=
  pi_div_four_sub_le_time gaussian (fun _ hg => hg.1) parity parity_symm parity_parity
    (fun _ hg => parity_nonneg hg) hJ hT h h0 G hG ht hodd he

end Gaussian

end QSL.GaussianFloor
