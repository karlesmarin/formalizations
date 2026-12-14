/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.WindowContinuity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Compact

/-!
# Two windows with unknown gain

Proves that the quotient of intensities determines the compactified coupling with two-sided bounds
up to the endpoints. Uses bounded measurable ordered weights for a finite positive measure on a
compact set of positive transfers.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX

open MeasureTheory Set Filter

variable {ι : Type*} [Fintype ι]

/-- Window data on a set of transfers. Compactness of S enters the theorems below. -/
structure Windows (c : Channel ι) (S : Set ℝ) where
  positive : ∀ s : S, 0 < (s : ℝ)
  μ : Measure S
  finite : IsFiniteMeasure μ
  a : S → ℝ
  b : S → ℝ
  meas_a : Measurable a
  meas_b : Measurable b
  nonneg_a : ∀ s, 0 ≤ a s
  nonneg_b : ∀ s, 0 ≤ b s
  bounded : ∃ B, ∀ s, a s ≤ B ∧ b s ≤ B
  ordered : ∀ s t : S, (s : ℝ) < t → a s * b t - a t * b s ≥ 0
  strict : 0 < (μ.prod μ) {p : S × S |
    (p.1 : ℝ) < p.2 ∧ 0 < a p.1 * b p.2 - a p.2 * b p.1 ∧ c.g p.1 * c.g p.2 ≠ 0}

namespace Windows

attribute [local instance] Windows.finite

variable {c : Channel ι} {S : Set ℝ} (w : Windows c S)
variable {x y : ℝ}

/-- Window response after cancelling the common factor. -/
def avg (h : S → ℝ) (x : ℝ) : ℝ := ∫ s, h s * c.signal s x ∂w.μ

/-- Ratio including both compactified endpoints. -/
def quotient (x : ℝ) : ℝ := w.avg w.b x / w.avg w.a x

/-- Physical integrated intensity of the original matrix amplitude. -/
def intensity [DecidableEq ι] (h : S → ℝ) (y : ℝ) : ℝ :=
  ∫ s, h s * ‖c.matrixAmp s y‖ ^ 2 ∂w.μ

def weight (p : S × S) : ℝ :=
  w.a p.1 * w.b p.2 - w.a p.2 * w.b p.1

def numerator (x y : ℝ) : ℝ :=
  ∫ p : S × S, w.weight p * c.slope p.1 p.2 x y ∂w.μ.prod w.μ

def secant (x y : ℝ) : ℝ :=
  w.numerator x y / (2 * w.avg w.a x * w.avg w.a y)

private theorem int_a : Integrable w.a w.μ := by
  obtain ⟨B, h⟩ := w.bounded
  exact Integrable.of_bound w.meas_a.aestronglyMeasurable B
    (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs, abs_of_nonneg (w.nonneg_a s)]
      using (h s).1)

private theorem int_b : Integrable w.b w.μ := by
  obtain ⟨B, h⟩ := w.bounded
  exact Integrable.of_bound w.meas_b.aestronglyMeasurable B
    (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs, abs_of_nonneg (w.nonneg_b s)]
      using (h s).2)

private theorem int_weight : Integrable w.weight (w.μ.prod w.μ) := by
  have h := (w.int_a.mul_prod w.int_b).sub (w.int_b.mul_prod w.int_a)
  have e : w.weight = (fun p : S × S => w.a p.1 * w.b p.2) -
      (fun p : S × S => w.b p.1 * w.a p.2) := by
    funext p
    simp only [weight, Pi.sub_apply, mul_comm (w.b p.1)]
  rw [e]
  exact h

/-- A fixed integrable weight and a continuous parameter kernel on a compact product. -/
private theorem weighted {P Z : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [CompactSpace P] [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {ν : Measure Z} {h : Z → ℝ} (hh : Integrable h ν)
    (F : P → Z → ℝ) (hF : Continuous (fun p : P × Z => F p.1 p.2)) :
    (∀ x, Integrable (fun z => h z * F x z) ν) ∧
      Continuous (fun x => ∫ z, h z * F x z ∂ν) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hi (x : P) : Integrable (fun z => h z * F x z) ν :=
    hh.mul_bdd (g := F x) (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (Eventually.of_forall fun z => hC (x, z) (mem_univ _))
  refine ⟨hi, continuous_of_dominated (fun x => (hi x).aestronglyMeasurable) ?_
    (hh.norm.mul_const C) ?_⟩
  · intro x
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (x, z) (mem_univ _)) (norm_nonneg _)
  · exact Eventually.of_forall fun z =>
      continuous_const.mul (hF.comp (Continuous.prodMk_left z))

variable [CompactSpace S]

private theorem avg_regular {h : S → ℝ} (hh : Integrable h w.μ) :
    (∀ x : Icc (0 : ℝ) 1, Integrable (fun s : S => h s * c.signal s x) w.μ) ∧
      Continuous (fun x : Icc (0 : ℝ) 1 => w.avg h x) :=
  weighted hh (fun (x : Icc (0 : ℝ) 1) (s : S) => c.signal s x)
    (c.continuous_signal (continuous_subtype_val.comp continuous_snd) (fun p => w.positive p.2)
      (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property))

private theorem num_regular :
    (∀ x y : Icc (0 : ℝ) 1,
      Integrable (fun p : S × S => w.weight p * c.slope p.1 p.2 x y) (w.μ.prod w.μ)) ∧
      Continuous (fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => w.numerator q.1 q.2) := by
  have h := weighted w.int_weight
    (fun (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (p : S × S) => c.slope p.1 p.2 q.1 q.2)
    (c.continuous_slope (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      (fun p => w.positive p.2.1)
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) (fun p => w.positive p.2.2)
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)) (fun p => p.1.1.property)
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) (fun p => p.1.2.property))
  exact ⟨fun x y => h.1 (x, y), h.2⟩

omit [CompactSpace S] in
private theorem weighted_slope_nonneg (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (p : S × S) :
    0 ≤ w.weight p * c.slope p.1 p.2 x y := by
  obtain ⟨s,t⟩ := p
  change 0 ≤ (w.a s * w.b t - w.a t * w.b s) * c.slope s t x y
  rcases lt_trichotomy (s : ℝ) (t : ℝ) with h | h | h
  · exact mul_nonneg (w.ordered s t h) (c.slope_nonneg (w.positive s) h hx hy)
  · have e : s = t := Subtype.ext h
    simp [e]
  · rw [c.slope_swap (t : ℝ) (s : ℝ), mul_neg, ← neg_mul, neg_sub]
    exact mul_nonneg (w.ordered t s h) (c.slope_nonneg (w.positive t) h hx hy)

private theorem num_pos (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : 0 < w.numerator x y := by
  have hi := w.num_regular.1 ⟨x, hx⟩ ⟨y, hy⟩
  apply (integral_pos_iff_support_of_nonneg (w.weighted_slope_nonneg hx hy) hi).mpr
  refine lt_of_lt_of_le w.strict (measure_mono ?_)
  intro p hp
  have h := c.slope_pos (w.positive p.1) hp.1 hx hy
    (left_ne_zero_of_mul hp.2.2) (right_ne_zero_of_mul hp.2.2)
  exact (mul_pos hp.2.1 h).ne'

/-- The strict set forces both integrated intensities to be positive, even at the endpoints. -/
theorem avg_pos (hx : x ∈ Icc 0 1) : 0 < w.avg w.a x ∧ 0 < w.avg w.b x := by
  let f := fun s : S => w.a s * c.signal s x
  let g := fun s : S => w.b s * c.signal s x
  have hf : Integrable f w.μ := (w.avg_regular w.int_a).1 ⟨x, hx⟩
  have hg : Integrable g w.μ := (w.avg_regular w.int_b).1 ⟨x, hx⟩
  have hfp (s : S) : 0 ≤ f s := mul_nonneg (w.nonneg_a s) (c.signal_nonneg _ _)
  have hgp (s : S) : 0 ≤ g s := mul_nonneg (w.nonneg_b s) (c.signal_nonneg _ _)
  have hprod : 0 < (∫ s, f s ∂w.μ) * ∫ t, g t ∂w.μ := by
    rw [← integral_prod_mul]
    apply (integral_pos_iff_support_of_nonneg
      (fun p : S × S => mul_nonneg (hfp p.1) (hgp p.2)) (hf.mul_prod hg)).mpr
    refine lt_of_lt_of_le w.strict (measure_mono ?_)
    intro p hp
    have hab := lt_of_le_of_lt (mul_nonneg (w.nonneg_a p.2) (w.nonneg_b p.1))
      (sub_pos.mp hp.2.1)
    have h₁ := c.signal_pos (w.positive p.1) (left_ne_zero_of_mul hp.2.2) hx
    have h₂ := c.signal_pos (w.positive p.2) (right_ne_zero_of_mul hp.2.2) hx
    exact (mul_pos (mul_pos (pos_of_mul_pos_left hab (w.nonneg_b p.2)) h₁)
      (mul_pos (pos_of_mul_pos_right hab (w.nonneg_a p.1)) h₂)).ne'
  exact ⟨pos_of_mul_pos_left hprod (integral_nonneg hgp),
    pos_of_mul_pos_right hprod (integral_nonneg hfp)⟩

/- Product integration of separated terms suffices. No exchange of a derivative and
an integral, and no differentiability assumption on the measured weights. -/
private theorem symmetrized (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    (y - x) * w.numerator x y =
      2 * (w.avg w.a x * w.avg w.b y - w.avg w.a y * w.avg w.b x) := by
  let ax := fun s : S => w.a s * c.signal s x
  let ay := fun s : S => w.a s * c.signal s y
  let bx := fun s : S => w.b s * c.signal s x
  let by' := fun s : S => w.b s * c.signal s y
  have iax : Integrable ax w.μ := (w.avg_regular w.int_a).1 ⟨x, hx⟩
  have iay : Integrable ay w.μ := (w.avg_regular w.int_a).1 ⟨y, hy⟩
  have ibx : Integrable bx w.μ := (w.avg_regular w.int_b).1 ⟨x, hx⟩
  have iby : Integrable by' w.μ := (w.avg_regular w.int_b).1 ⟨y, hy⟩
  calc
    _ = ∫ p : S × S,
        (ax p.1 * by' p.2 - ay p.1 * bx p.2) -
        (bx p.1 * ay p.2 - by' p.1 * ax p.2) ∂w.μ.prod w.μ := by
      rw [numerator, ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      dsimp only [ax, ay, bx, by', weight]
      rw [mul_left_comm (y - x), ← c.signal_det (w.positive p.1) (w.positive p.2) hx hy]
      ring
    _ = _ := by
      have i₁ : Integrable (fun p : S × S => ax p.1 * by' p.2 - ay p.1 * bx p.2)
          (w.μ.prod w.μ) := (iax.mul_prod iby).sub (iay.mul_prod ibx)
      have i₂ : Integrable (fun p : S × S => bx p.1 * ay p.2 - by' p.1 * ax p.2)
          (w.μ.prod w.μ) := (ibx.mul_prod iay).sub (iby.mul_prod iax)
      rw [integral_sub i₁ i₂,
        integral_sub (iax.mul_prod iby) (iay.mul_prod ibx),
        integral_sub (ibx.mul_prod iay) (iby.mul_prod iax),
        integral_prod_mul ax by', integral_prod_mul ay bx,
        integral_prod_mul bx ay, integral_prod_mul by' ax]
      unfold avg ax ay bx by'
      ring

private theorem secant_eq (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    w.quotient y - w.quotient x = (y - x) * w.secant x y := by
  have ha := (w.avg_pos hx).1
  have hb := (w.avg_pos hy).1
  unfold quotient secant
  field_simp
  linarith only [w.symmetrized hx hy]

private theorem secant_pos (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : 0 < w.secant x y :=
  div_pos (w.num_pos hx hy) (mul_pos (mul_pos zero_lt_two (w.avg_pos hx).1) (w.avg_pos hy).1)

private theorem continuous_secant :
    Continuous (fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => w.secant q.1 q.2) := by
  have ha := (w.avg_regular w.int_a).2
  exact w.num_regular.2.div
    ((continuous_const.mul (ha.comp continuous_fst)).mul (ha.comp continuous_snd))
    fun q => (mul_pos (mul_pos zero_lt_two (w.avg_pos q.1.property).1)
      (w.avg_pos q.2.property).1).ne'

/-- The extension is continuous on the closed interval, including its endpoint limits. -/
theorem continuous_quotient : ContinuousOn w.quotient (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (w.avg_regular w.int_b).2.div (w.avg_regular w.int_a).2
    fun p => (w.avg_pos p.property).1.ne'

theorem strictMono_quotient : StrictMonoOn w.quotient (Icc 0 1) := by
  intro x hx y hy hxy
  rw [← sub_pos, w.secant_eq hx hy]
  exact mul_pos (sub_pos.mpr hxy) (w.secant_pos hx hy)

/-- Uniform positive lower and finite upper Lipschitz bounds on the entire interval. -/
theorem biLipschitz_quotient :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      m * |y - x| ≤ |w.quotient y - w.quotient x| ∧
        |w.quotient y - w.quotient x| ≤ M * |y - x| := by
  have h := w.continuous_secant.continuousOn (s := univ)
  obtain ⟨m, hm, hlo⟩ := isCompact_univ.exists_forall_le' h
    (fun p _ => w.secant_pos p.1.property p.2.property)
  obtain ⟨q, _, hhi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h
  refine ⟨m, w.secant q.1 q.2, hm, w.secant_pos q.1.property q.2.property, ?_⟩
  intro x hx y hy
  let p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := (⟨x, hx⟩, ⟨y, hy⟩)
  rw [w.secant_eq hx hy, abs_mul, abs_of_pos (w.secant_pos hx hy), mul_comm |y - x|]
  exact ⟨mul_le_mul_of_nonneg_right (hlo p (mem_univ p)) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (hhi (mem_univ p)) (abs_nonneg _)⟩

omit [CompactSpace S] in
theorem intensity_eq [DecidableEq ι] (h : S → ℝ) (hy : 0 < y) :
    w.intensity h y = (y / (1 + y) ^ 2) ^ 2 * w.avg h (y / (1 + y)) := by
  rw [intensity, avg, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [c.compact_signal (w.positive s) hy, mul_left_comm]

/-- At every physical coupling the normalized quotient equals the measured ratio.
Any common strictly positive gain cancels. No endpoint division by zero is used. -/
theorem measured_ratio [DecidableEq ι] (hy : 0 < y) :
    0 < w.intensity w.a y ∧ 0 < w.intensity w.b y ∧
      ∀ gain : ℝ, 0 < gain →
        gain * w.intensity w.b y / (gain * w.intensity w.a y) =
          w.quotient (y / (1 + y)) := by
  have hx : y / (1 + y) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)⟩
  have hp : 0 < (y / (1 + y) ^ 2) ^ 2 := by positivity
  obtain ⟨ha, hb⟩ := w.avg_pos hx
  rw [w.intensity_eq w.a hy, w.intensity_eq w.b hy]
  refine ⟨mul_pos hp ha, mul_pos hp hb, ?_⟩
  intro gain hgain
  rw [mul_div_mul_left _ _ hgain.ne', mul_div_mul_left _ _ hp.ne', quotient]

/-- Two ordered windows. The continuous extension to [0,1] is strictly increasing
and bi-Lipschitz. Its restriction to the physical domain is the ratio I₂/I₁. -/
theorem two_windows [DecidableEq ι] :
    (∀ y : ℝ, 0 < y →
      w.intensity w.b y / w.intensity w.a y = w.quotient (y / (1 + y))) ∧
    ContinuousOn w.quotient (Icc 0 1) ∧ StrictMonoOn w.quotient (Icc 0 1) ∧
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      m * |y - x| ≤ |w.quotient y - w.quotient x| ∧
        |w.quotient y - w.quotient x| ≤ M * |y - x| := by
  refine ⟨?_, w.continuous_quotient, w.strictMono_quotient, w.biLipschitz_quotient⟩
  intro y hy
  simpa only [one_mul] using (w.measured_ratio hy).2.2 1 one_pos

omit [CompactSpace S] in
/-- The measured intensities do not require knowledge of the common phase. -/
theorem intensity_phase [DecidableEq ι] (h : S → ℝ) (d : Channel ι) (p : ℂ)
    (hp : ‖p‖ = 1) (hb : d.b = c.b) (hv : ∀ i, d.v i = p * c.v i) (hy : 0 ≤ y) :
    (∫ s : S, h s * ‖d.matrixAmp s y‖ ^ 2 ∂w.μ) = w.intensity h y := by
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [c.phase_invariance d p hp hb hv (w.positive s) hy]

end Windows
end GHUX
