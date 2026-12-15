/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact

/-!
# QSL: multilevel lower bound for a single-ladder drive

For a drive H = H_diag + (u b^dagger + u* b)/2 with |u| <= Omega on any number of levels, for which
the amplitude a0 is differentiable at every time (for instance u and d continuous;
piecewise-constant drives with jumps are NOT covered), the amplitudes a0, a1 of |0> and |1> obey i
a0' = d a0 + u* a1/2 (d real) and |a0|^2 + |a1|^2 <= 1. The angle theta = arccos|a0| starting at 0
satisfies theta(T) <= Omega T/2 (via the mean value theorem on the intervals where 0 < theta <
pi/2). Hence a0(T) = 0 gives pi <= Omega T, a transfer fidelity |a1(T)|^2 >= 1 - eps gives 2 arccos
sqrt(eps) <= Omega T, and Omega T <= pi gives |a1(T)| <= sin(Omega T/2). The reduction of the full
Hamiltonian to the two amplitude equations is a hypothesis (structure Evolution); not formalized:
piecewise-constant drives (the numerical search of the paper), the bound on |U01|, the trace-metric
bound T >= 2 arcsin(1-e)/Omega, and the numerical rows (4-level table, 6% above the bound, IBM
times).

## Main results

* `QSLMultilevel.angle_le`: arccos|a0(T)| <= Omega T/2
* `QSLMultilevel.time_ge_pi`: a0(T) = 0 implies pi <= Omega T
* `QSLMultilevel.time_ge_fidelity`: |a1(T)|^2 >= 1 - eps implies 2 arccos sqrt(eps) <= Omega T
* `QSLMultilevel.amp_le_sin`: Omega T <= pi implies |a1(T)| <= sin(Omega T/2)

## References

* C. Marin, Quantum speed limits for transmon gates (blueprint qsl-diagnostics), Proposition r:lower (multilevel lower bound).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QSLMultilevel

open Complex Real

/-- The two amplitude equations of `|0⟩` and `|1⟩` for the drive `½ (u b† + u* b)`, with the bound
`|u| ≤ Ω`, the norm bound `|a₀|² + |a₁|² ≤ 1` and the initial state `|0⟩`. -/
structure Evolution (Ω : ℝ) (u : ℝ → ℂ) (d : ℝ → ℝ) (a0 a1 : ℝ → ℂ) : Prop where
  drive : ∀ t, ‖u t‖ ≤ Ω
  deriv0 : ∀ t, HasDerivAt a0 (-I * ((d t : ℂ) * a0 t + (1 / 2 : ℂ) * starRingEnd ℂ (u t) * a1 t)) t
  norm_le : ∀ t, ‖a0 t‖ ^ 2 + ‖a1 t‖ ^ 2 ≤ 1
  start : ‖a0 0‖ = 1

variable {Ω : ℝ} {u : ℝ → ℂ} {d : ℝ → ℝ} {a0 a1 : ℝ → ℂ}

theorem Evolution.nonneg (E : Evolution Ω u d a0 a1) : 0 ≤ Ω :=
  (norm_nonneg _).trans (E.drive 0)

/-- The derivative of the population `p = |a₀|²`. -/
noncomputable def pder (u : ℝ → ℂ) (d : ℝ → ℝ) (a0 a1 : ℝ → ℂ) (t : ℝ) : ℝ :=
  2 * inner ℝ (a0 t) (-I * ((d t : ℂ) * a0 t + (1 / 2 : ℂ) * starRingEnd ℂ (u t) * a1 t))

theorem Evolution.hasDerivAt_p (E : Evolution Ω u d a0 a1) (t : ℝ) :
    HasDerivAt (fun s => ‖a0 s‖ ^ 2) (pder u d a0 a1 t) t :=
  (E.deriv0 t).norm_sq

/-- `|ṗ| ≤ |u| |a₀| |a₁|`. -/
theorem Evolution.abs_pder (E : Evolution Ω u d a0 a1) (t : ℝ) :
    |pder u d a0 a1 t| ≤ Ω * (‖a0 t‖ * ‖a1 t‖) := by
  have key : pder u d a0 a1 t = Complex.im (starRingEnd ℂ (a0 t) * starRingEnd ℂ (u t) * a1 t) := by
    unfold pder
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [key]
  calc |Complex.im (starRingEnd ℂ (a0 t) * starRingEnd ℂ (u t) * a1 t)|
      ≤ ‖starRingEnd ℂ (a0 t) * starRingEnd ℂ (u t) * a1 t‖ := Complex.abs_im_le_norm _
    _ = ‖a0 t‖ * ‖u t‖ * ‖a1 t‖ := by simp
    _ ≤ ‖a0 t‖ * Ω * ‖a1 t‖ := by
        gcongr
        exact E.drive t
    _ = Ω * (‖a0 t‖ * ‖a1 t‖) := by ring

/-- The angle `θ = arccos |a₀|`. -/
noncomputable def theta (a0 : ℝ → ℂ) (t : ℝ) : ℝ := Real.arccos ‖a0 t‖

/-- The candidate derivative of `θ`, valid where `0 < |a₀| < 1`. -/
noncomputable def thder (u : ℝ → ℂ) (d : ℝ → ℝ) (a0 a1 : ℝ → ℂ) (t : ℝ) : ℝ :=
  -(1 / Real.sqrt (1 - (Real.sqrt (‖a0 t‖ ^ 2)) ^ 2)) *
    (pder u d a0 a1 t / (2 * Real.sqrt (‖a0 t‖ ^ 2)))

theorem Evolution.hasDerivAt_theta (E : Evolution Ω u d a0 a1) {t : ℝ}
    (h0 : 0 < ‖a0 t‖) (h1 : ‖a0 t‖ < 1) : HasDerivAt (theta a0) (thder u d a0 a1 t) t := by
  have hp : HasDerivAt (fun s => ‖a0 s‖ ^ 2) (pder u d a0 a1 t) t := E.hasDerivAt_p t
  have hpos : ‖a0 t‖ ^ 2 ≠ 0 := by positivity
  have hs : HasDerivAt (fun s => Real.sqrt (‖a0 s‖ ^ 2))
      (pder u d a0 a1 t / (2 * Real.sqrt (‖a0 t‖ ^ 2))) t := hp.sqrt hpos
  have hsq : Real.sqrt (‖a0 t‖ ^ 2) = ‖a0 t‖ := Real.sqrt_sq (norm_nonneg _)
  have hac : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (Real.sqrt (‖a0 t‖ ^ 2)) ^ 2)))
      (Real.sqrt (‖a0 t‖ ^ 2)) := by
    apply Real.hasDerivAt_arccos
    · rw [hsq]; linarith
    · rw [hsq]; exact h1.ne
  have := hac.comp t hs
  have e : theta a0 = Real.arccos ∘ (fun s => Real.sqrt (‖a0 s‖ ^ 2)) := by
    funext s
    simp [theta, Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  exact this

theorem Evolution.abs_thder (E : Evolution Ω u d a0 a1) {t : ℝ}
    (h0 : 0 < ‖a0 t‖) (h1 : ‖a0 t‖ < 1) : |thder u d a0 a1 t| ≤ Ω / 2 := by
  have hsq : Real.sqrt (‖a0 t‖ ^ 2) = ‖a0 t‖ := Real.sqrt_sq (norm_nonneg _)
  unfold thder
  rw [hsq]
  have hq : 0 < Real.sqrt (1 - ‖a0 t‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hn : ‖a1 t‖ ≤ Real.sqrt (1 - ‖a0 t‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [E.norm_le t])
  have hb := E.abs_pder t
  have hb2 : |pder u d a0 a1 t| ≤ Ω * (‖a0 t‖ * Real.sqrt (1 - ‖a0 t‖ ^ 2)) :=
    hb.trans (by gcongr; exact E.nonneg)
  have e : -(1 / Real.sqrt (1 - ‖a0 t‖ ^ 2)) * (pder u d a0 a1 t / (2 * ‖a0 t‖))
      = -(pder u d a0 a1 t) / (2 * ‖a0 t‖ * Real.sqrt (1 - ‖a0 t‖ ^ 2)) := by
    field_simp
  have hd : 0 < 2 * ‖a0 t‖ * Real.sqrt (1 - ‖a0 t‖ ^ 2) := mul_pos (mul_pos two_pos h0) hq
  rw [e, abs_div, abs_neg, abs_of_pos hd, div_le_iff₀ hd]
  nlinarith [hb2]


theorem theta_nonneg (a0 : ℝ → ℂ) (t : ℝ) : 0 ≤ theta a0 t := Real.arccos_nonneg _

theorem theta_le_pi_two (a0 : ℝ → ℂ) (t : ℝ) : theta a0 t ≤ π / 2 :=
  Real.arccos_le_pi_div_two.2 (norm_nonneg _)

theorem Evolution.theta_zero (E : Evolution Ω u d a0 a1) : theta a0 0 = 0 := by
  simp [theta, E.start]

theorem Evolution.continuous_theta (E : Evolution Ω u d a0 a1) : Continuous (theta a0) :=
  Real.continuous_arccos.comp
    (continuous_norm.comp (continuous_iff_continuousAt.2 fun t => (E.deriv0 t).continuousAt))

theorem norm_bounds_of_theta {a0 : ℝ → ℂ} {x : ℝ} (h0 : 0 < theta a0 x) (h1 : theta a0 x < π / 2) :
    0 < ‖a0 x‖ ∧ ‖a0 x‖ < 1 :=
  ⟨Real.arccos_lt_pi_div_two.1 h1, Real.arccos_pos.1 h0⟩

/-- The angle bound: `arccos |a₀(T)| ≤ Ω T / 2` for `T ≥ 0`. -/
theorem angle_le (E : Evolution Ω u d a0 a1) {T : ℝ} (hT : 0 ≤ T) : theta a0 T ≤ Ω * T / 2 := by
  by_contra hcon
  push Not at hcon
  have hΩ := E.nonneg
  have hθpos : 0 < theta a0 T := lt_of_le_of_lt (by positivity) hcon
  have hθle : theta a0 T ≤ π / 2 := theta_le_pi_two a0 T
  have hcont := E.continuous_theta
  have hS : IsCompact (Set.Icc 0 T ∩ {t | theta a0 T ≤ theta a0 t}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hcont)
  have hSne : (Set.Icc 0 T ∩ {t | theta a0 T ≤ theta a0 t}).Nonempty :=
    ⟨T, by simp [hT]⟩
  obtain ⟨t3, ⟨ht3I, ht3θ⟩, ht3min⟩ := hS.exists_isLeast hSne
  have ht3θ' : theta a0 T ≤ theta a0 t3 := by simpa using ht3θ
  have mem3 : ∀ x, 0 ≤ x → x ≤ T → theta a0 T ≤ theta a0 x →
      x ∈ Set.Icc 0 T ∩ {t | theta a0 T ≤ theta a0 t} := fun x h1 h2 h3 => by
    simp [h1, h2, h3]
  have hZ : IsCompact (Set.Icc 0 t3 ∩ {t | theta a0 t = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hcont continuous_const)
  have hZne : (Set.Icc 0 t3 ∩ {t | theta a0 t = 0}).Nonempty :=
    ⟨0, by simp [E.theta_zero, ht3I.1]⟩
  obtain ⟨t0, ⟨ht0I, ht0z⟩, ht0max⟩ := hZ.exists_isGreatest hZne
  have ht0z' : theta a0 t0 = 0 := by simpa using ht0z
  have memZ : ∀ x, 0 ≤ x → x ≤ t3 → theta a0 x = 0 →
      x ∈ Set.Icc 0 t3 ∩ {t | theta a0 t = 0} := fun x h1 h2 h3 => by
    simp [h1, h2, h3]
  have hlt : t0 < t3 := by
    refine lt_of_le_of_ne ht0I.2 fun h => ?_
    rw [h] at ht0z'
    have : theta a0 T ≤ 0 := by
      have h3 : theta a0 T ≤ theta a0 t3 := ht3θ'
      rw [ht0z'] at h3
      exact h3
    linarith
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (theta a0) (thder u d a0 a1) hlt
    hcont.continuousOn (fun x hx => by
      have hxt3 : x < t3 := hx.2
      have hx0 : 0 ≤ x := ht0I.1.trans hx.1.le
      have hxT : x ≤ T := hxt3.le.trans ht3I.2
      have hlow : theta a0 x < theta a0 T := by
        by_contra hge
        push Not at hge
        exact absurd (ht3min (mem3 x hx0 hxT hge)) (not_le.2 hxt3)
      have hne : theta a0 x ≠ 0 := fun hz =>
        absurd (ht0max (memZ x hx0 hxt3.le hz)) (not_le.2 hx.1)
      have hpos : 0 < theta a0 x := lt_of_le_of_ne (theta_nonneg a0 x) (Ne.symm hne)
      obtain ⟨b0, b1⟩ := norm_bounds_of_theta hpos (lt_of_lt_of_le hlow hθle)
      exact E.hasDerivAt_theta b0 b1)
  have hcb : |thder u d a0 a1 c| ≤ Ω / 2 := by
    have hc0 : 0 ≤ c := ht0I.1.trans hc.1.le
    have hcT : c ≤ T := hc.2.le.trans ht3I.2
    have hlow : theta a0 c < theta a0 T := by
      by_contra hge
      push Not at hge
      exact absurd (ht3min (mem3 c hc0 hcT hge)) (not_le.2 hc.2)
    have hne : theta a0 c ≠ 0 := fun hz =>
      absurd (ht0max (memZ c hc0 hc.2.le hz)) (not_le.2 hc.1)
    have hpos : 0 < theta a0 c := lt_of_le_of_ne (theta_nonneg a0 c) (Ne.symm hne)
    obtain ⟨b0, b1⟩ := norm_bounds_of_theta hpos (lt_of_lt_of_le hlow hθle)
    exact E.abs_thder b0 b1
  have hd : 0 < t3 - t0 := sub_pos.2 hlt
  have e : theta a0 t3 - theta a0 t0 = thder u d a0 a1 c * (t3 - t0) := by
    field_simp at hcd
    linarith
  rw [ht0z'] at e
  have h1 : thder u d a0 a1 c * (t3 - t0) ≤ Ω / 2 * (t3 - t0) :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans hcb) hd.le
  have h2 : t3 - t0 ≤ T := by linarith [ht0I.1, ht3I.2]
  have h3 : Ω / 2 * (t3 - t0) ≤ Ω / 2 * T := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : theta a0 T ≤ theta a0 t3 := ht3θ'
  linarith

/-- An X gate (`a₀(T) = 0`) needs `T ≥ π/Ω`, written without division. -/
theorem time_ge_pi (E : Evolution Ω u d a0 a1) {T : ℝ} (hT : 0 ≤ T) (h : a0 T = 0) :
    π ≤ Ω * T := by
  have := angle_le E hT
  simp only [theta, h, norm_zero, Real.arccos_zero] at this
  linarith

/-- A transfer fidelity `|a₁(T)|² ≥ 1 - ε` needs `2 arccos √ε ≤ Ω T`. -/
theorem time_ge_fidelity (E : Evolution Ω u d a0 a1) {T ε : ℝ} (hT : 0 ≤ T)
    (hε : 1 - ε ≤ ‖a1 T‖ ^ 2) : 2 * Real.arccos (Real.sqrt ε) ≤ Ω * T := by
  have h1 := angle_le E hT
  have hn := E.norm_le T
  have hsq : ‖a0 T‖ ≤ Real.sqrt ε :=
    Real.le_sqrt_of_sq_le (by linarith)
  have : Real.arccos (Real.sqrt ε) ≤ theta a0 T := Real.arccos_le_arccos hsq
  linarith

/-- For `Ω T ≤ π` the amplitude of `|1⟩` obeys `|a₁(T)| ≤ sin(Ω T / 2)`. -/
theorem amp_le_sin (E : Evolution Ω u d a0 a1) {T : ℝ} (hT : 0 ≤ T) (hΩT : Ω * T ≤ π) :
    ‖a1 T‖ ≤ Real.sin (Ω * T / 2) := by
  have h1 := angle_le E hT
  have hn := E.norm_le T
  have hΩ := E.nonneg
  have hcos : Real.cos (theta a0 T) = ‖a0 T‖ :=
    Real.cos_arccos (by linarith [norm_nonneg (a0 T)]) (by nlinarith [norm_nonneg (a1 T), norm_nonneg (a0 T)])
  have hsin_nonneg : 0 ≤ Real.sin (theta a0 T) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (theta_nonneg a0 T) ((theta_le_pi_two a0 T).trans (by linarith [Real.pi_pos]))
  have hsq : ‖a1 T‖ ^ 2 ≤ Real.sin (theta a0 T) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (theta a0 T)
    rw [hcos] at this
    linarith
  have h2 : ‖a1 T‖ ≤ Real.sin (theta a0 T) := by
    have := abs_le_of_sq_le_sq hsq hsin_nonneg
    exact (le_abs_self _).trans this
  refine h2.trans (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ h1)
  · linarith [theta_nonneg a0 T, Real.pi_pos]
  · linarith

end QSLMultilevel
