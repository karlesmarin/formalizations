/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.KinematicBound
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angular bound for the neutrino exchange rate

The starting points are Asaka's unpolarized differential expression and the pointwise bounds for
two complex amplitudes. The control of the interference term is proved, it is integrated exactly
in the angular cosine, and the factor K is recovered in the domain 0≤y<1. Widths, experimental
cuts and other diagrams are not included.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Kinematic
noncomputable section
open Real Set MeasureTheory
open scoped ComplexConjugate

variable {s y c M f : ℝ} {a b : ℂ}

def ratio (y : ℝ) := (1-y^2)/4
def zminus (y c : ℝ) := 1+y^2-2*y*c
def zplus (y c : ℝ) := 1+y^2+2*y*c
def T (s y c : ℝ) := s*zminus y c/4
def U (s y c : ℝ) := s*zplus y c/4

def weight (s y p : ℝ) :=
  y^2*p^2 + 4*(ratio y)*(1-2*ratio y)*s*p + 4*(1-ratio y)*(ratio y)^2*s^2

def mix (s y p q : ℝ) := y^2*p*q + 4*(ratio y)^3*s^2

def differential (f s y c : ℝ) (a b : ℂ) :=
  f^2*y/(32*π)*(weight s y (T s y c)*‖a‖^2 + weight s y (U s y c)*‖b‖^2 +
    2*mix s y (T s y c) (U s y c)*(a*conj b).re)

def coeffA (y : ℝ) := (1-y^2)*(3+2*y^2+3*y^4)/(1+y^2)
def coeffB (y : ℝ) := (3+y^2)*(1-y^2)^2

def density (y c : ℝ) := y*(4*y^2 +
  coeffA y*(1/zminus y c + 1/zplus y c) +
  coeffB y*(1/zminus y c ^ 2 + 1/zplus y c ^ 2))

def primitive (y c : ℝ) := 4*y^3*c +
  coeffA y/2*(log (zplus y c)-log (zminus y c)) +
  coeffB y/2*(1/zminus y c-1/zplus y c)

theorem transfers {m : ℝ} (hs : 0 < s) (hm : 0 < m) (hk : 4*m^2 ≤ s)
    (hy : y = Real.sqrt (1-4*m^2/s)) (c : ℝ) :
    y ∈ Ico 0 1 ∧ ratio y = m^2/s ∧
    T s y c = s*(1-y*c)/2-m^2 ∧ U s y c = s*(1+y*c)/2-m^2 := by
  have hn : 0 ≤ 1-4*m^2/s := sub_nonneg.mpr (by rw [div_le_iff₀ hs,one_mul]; exact hk)
  have he : y^2 = 1-4*m^2/s := hy ▸ Real.sq_sqrt hn
  refine ⟨⟨by rw [hy]; exact Real.sqrt_nonneg _,?_⟩,?_,?_,?_⟩
  · have hu : 0 < 4*m^2/s := by positivity
    nlinarith only [he,hu]
  · rw [ratio,he]; ring
  · rw [T,zminus,he]; field_simp; ring
  · rw [U,zplus,he]; field_simp; ring

theorem z_positive (hy : y ∈ Ico 0 1) (hc : c ∈ Icc (-1) 1) :
    0 < zminus y c ∧ 0 < zplus y c := by
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hy.2.ne')
  unfold zminus zplus
  constructor <;> linarith only [hp,mul_le_mul_of_nonneg_left hc.1 hy.1,
    mul_le_mul_of_nonneg_left hc.2 hy.1]

theorem transfer_positive (hs : 0 < s) (hy : y ∈ Ico 0 1) (hc : c ∈ Icc (-1) 1) :
    0 < T s y c ∧ 0 < U s y c := by
  obtain ⟨hp,hq⟩ := z_positive hy hc
  unfold T U
  constructor <;> positivity

private theorem angular_identity (hs : 0 < s) (hy : y ∈ Ico 0 1) (hc : c ∈ Icc (-1) 1) :
    y*(weight s y (T s y c)/(T s y c)^2 + weight s y (U s y c)/(U s y c)^2 +
      2*mix s y (T s y c) (U s y c)/(T s y c*U s y c)) = density y c := by
  obtain ⟨hp,hq⟩ := z_positive hy hc
  have hr : 1+y^2 ≠ 0 := by positivity
  unfold weight mix ratio density coeffA coeffB T U
  field_simp
  unfold zminus zplus
  ring

theorem differential_bound (hs : 0 < s) (hy : y ∈ Ico 0 1) (hc : c ∈ Icc (-1) 1)
    (ha : T s y c*‖a‖ ≤ M) (hb : U s y c*‖b‖ ≤ M) (f : ℝ) :
    differential f s y c a b ≤ f^2*M^2/(32*π) * density y c := by
  obtain ⟨hp,hq⟩ := transfer_positive hs hy hc
  have hm := (mul_nonneg hp.le (norm_nonneg a)).trans ha
  have hv : 0 < ratio y := by unfold ratio; nlinarith only [hy.1,hy.2]
  have hw : ratio y ≤ 1/4 := by unfold ratio; linarith only [sq_nonneg y]
  have hd : 0 ≤ 1-2*ratio y := by linarith only [hw]
  have he : 0 ≤ 1-ratio y := by linarith only [hw]
  have hu : 0 ≤ weight s y (T s y c) := by unfold weight; positivity
  have hx : 0 ≤ weight s y (U s y c) := by unfold weight; positivity
  have hz : 0 ≤ mix s y (T s y c) (U s y c) := by unfold mix; positivity
  have h1 : ‖a‖ ≤ M/T s y c := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le ha)
  have h2 : ‖b‖ ≤ M/U s y c := (le_div_iff₀ hq).mpr ((mul_comm _ _).trans_le hb)
  have h3 : (a*conj b).re ≤ (M/T s y c)*(M/U s y c) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    gcongr
  have h0 := hy.1
  unfold differential
  calc
    _ ≤ f^2*y/(32*π)*(weight s y (T s y c)*(M/T s y c)^2 +
        weight s y (U s y c)*(M/U s y c)^2 +
        2*mix s y (T s y c) (U s y c)*((M/T s y c)*(M/U s y c))) := by
      have hπ := Real.pi_pos
      gcongr
    _ = _ := by
      rw [← angular_identity hs hy hc]
      ring

theorem der_primitive (hy : y ∈ Ico 0 1) (hc : c ∈ Icc (-1) 1) :
    HasDerivAt (primitive y) (density y c) c := by
  obtain ⟨hp,hq⟩ := z_positive hy hc
  have hm : HasDerivAt (zminus y) (-(2*y)) c := by
    unfold zminus
    simpa only [mul_one] using (((hasDerivAt_id' c).const_mul (2*y)).const_sub (1+y^2))
  have hplus : HasDerivAt (zplus y) (2*y) c := by
    unfold zplus
    simpa only [mul_one] using (((hasDerivAt_id' c).const_mul (2*y)).const_add (1+y^2))
  have hlog := ((hplus.log hq.ne').sub (hm.log hp.ne')).const_mul (coeffA y/2)
  have hc' := hasDerivAt_const c (1:ℝ)
  have hrat := ((hc'.div hm hp.ne').sub (hc'.div hplus hq.ne')).const_mul (coeffB y/2)
  have hh := (((hasDerivAt_id' c).const_mul (4*y^3)).add hlog).add hrat
  convert hh using 1
  · rfl
  · unfold density
    ring

private theorem endpoints (hy : y ∈ Ico 0 1) :
    primitive y 1 - primitive y (-1) = 2*K y := by
  have h1 : 0 < 1+y := by linarith only [hy.1]
  have h2 : 0 < 1-y := sub_pos.mpr hy.2
  have hp : zminus y 1 = (1-y)^2 := by unfold zminus; ring
  have hq : zplus y 1 = (1+y)^2 := by unfold zplus; ring
  have ha : zplus y (-1) = (1-y)^2 := by unfold zplus; ring
  have hb : zminus y (-1) = (1+y)^2 := by unfold zminus; ring
  rw [primitive,primitive,hp,hq,ha,hb,K,Real.artanh_eq_half_log
    ⟨by linarith only [hy.1],hy.2.le⟩,Real.log_div h1.ne' h2.ne',log_pow,log_pow]
  unfold coeffA coeffB
  norm_num
  field_simp
  ring

theorem density_integrable (hy : y ∈ Ico 0 1) :
    IntervalIntegrable (density y) volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro z hz
  obtain ⟨hp,hq⟩ := z_positive hy hz
  have hm := hp.ne'
  have hn := hq.ne'
  have hm2 := pow_ne_zero 2 hm
  have hn2 := pow_ne_zero 2 hn
  apply ContinuousAt.continuousWithinAt
  have hc : ContinuousAt (zminus y) z := by unfold zminus; fun_prop
  have hd : ContinuousAt (zplus y) z := by unfold zplus; fun_prop
  unfold density
  fun_prop

theorem angular_integral (hy : y ∈ Ico 0 1) :
    (∫ c in (-1:ℝ)..1, density y c) = 2*K y := by
  rw [← endpoints hy]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (density_integrable hy)
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact fun _ hc => der_primitive hy hc

/-- Only the two pointwise envelope bounds and integrability of the given tree-level
differential rate are needed. In particular there is no assertion about experimental cuts. -/
theorem rate (hs : 0 < s) (hy : y ∈ Ico 0 1) (f : ℝ) (a b : ℝ → ℂ)
    (ha : ∀ c ∈ Icc (-1) 1, T s y c*‖a c‖ ≤ M)
    (hb : ∀ c ∈ Icc (-1) 1, U s y c*‖b c‖ ≤ M)
    (hi : IntervalIntegrable (fun c => differential f s y c (a c) (b c)) volume (-1) 1) :
    (∫ c in (-1:ℝ)..1, differential f s y c (a c) (b c)) ≤ f^2*M^2/(16*π)*K y := by
  calc
    _ ≤ ∫ c in (-1:ℝ)..1, f^2*M^2/(32*π)*density y c :=
      intervalIntegral.integral_mono_on (by norm_num) hi
        ((density_integrable hy).const_mul _) (fun c hc =>
          differential_bound hs hy hc (ha c hc) (hb c hc) f)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,angular_integral hy]
      ring

end
end GHUX.Kinematic
