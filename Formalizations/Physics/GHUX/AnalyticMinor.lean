/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Propagator
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Vanishing order of a minor with saturated support

At positive transfer, real analyticity with complex values is proved for the determinants that
define the numerator and the denominator. The multiplicity of the physical minor is twice that of
the minor of the conservative part. The statement includes the null germ with infinite order and
requires as many nonzero sources as active channels.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.AnalyticMinor
open Matrix Finset GHUX.Minors GHUX.Propagator Filter
open scoped Topology

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

theorem det_analytic {M : ℝ → Matrix ι ι ℂ} {x : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) :
    AnalyticAt ℝ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i)

theorem analytic_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
    refine (((analyticAt_id.log hx).mul
      (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr ?_
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

private theorem analytic_shift {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ shift x := by
  exact analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (analytic_sqrt hx))

theorem analytic_denominator (D : Matrix ι κ ℂ) (p : ι → ℂ) (r : κ → ℂ) (x : ℝ) :
    AnalyticAt ℝ (denominator D p r) x := by
  unfold denominator
  apply det_analytic
  intro i j
  simp only [gram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((Complex.ofRealCLM.analyticAt _).mul analyticAt_const).add analyticAt_const

omit [Fintype ι] [Fintype κ] in
private theorem analytic_crossing (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (i j : ι ⊕ κ) :
    AnalyticAt ℝ (fun y => crossing D y i j) x := by
  cases i <;> cases j <;> simp only [crossing, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
  · exact (analytic_shift hx).mul analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (analytic_shift hx).mul analyticAt_const

theorem analytic_conserved (D : Matrix ι κ ℂ) (E : Finset ι) (S : Finset (ι ⊕ κ))
    {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ (conservedMinor D E S) x := by
  unfold conservedMinor minor
  split_ifs
  · exact det_analytic fun _ _ => analytic_crossing D hx _ _
  · exact analyticAt_const

variable {p : ι → ℂ} {r : κ → ℂ} {E : Finset ι} {S : Finset (ι ⊕ κ)}

private theorem saturated_germ (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x)
    (hs : sites p r E S) (heq : E.card = S.card) :
    physical D p r E =ᶠ[𝓝 x]
      (fun y => coefficient p r S * conservedMinor D E S y ^ 2 / denominator D p r y) := by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact (eq_div_iff (show denominator D p r y ≠ 0 from (gram_unit _ hy).ne_zero)).mpr
    ((mul_comm _ _).trans (port_saturation D hy hs heq))

theorem analytic_physical (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (hs : sites p r E S)
    (heq : E.card = S.card) : AnalyticAt ℝ (physical D p r E) x := by
  have hu : denominator D p r x ≠ 0 := (gram_unit _ hx).ne_zero
  have ha := ((analyticAt_const (v := coefficient p r S)).mul
    ((analytic_conserved D E S hx).pow 2)).div (analytic_denominator D p r x) hu
  exact ha.congr (saturated_germ D hx hs heq).symm

/-- At every positive point, including a locally zero response, multiplicity depends
only on the conserved coupling, the channels and the positions of the sources. -/
theorem multiplicity (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (hs : sites p r E S)
    (heq : E.card = S.card) :
    analyticOrderAt (physical D p r E) x =
      analyticOrderAt (conservedMinor D E S) x + analyticOrderAt (conservedMinor D E S) x := by
  have h := saturated_germ D hx hs heq
  by_cases htop : analyticOrderAt (conservedMinor D E S) x = ⊤
  · rw [htop, top_add]
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [h, analyticOrderAt_eq_top.mp htop] with y hy hz
    simp [hy, hz]
  · let n := analyticOrderNatAt (conservedMinor D E S) x
    have hn : analyticOrderAt (conservedMinor D E S) x = (n : ℕ∞) :=
      (Nat.cast_analyticOrderNatAt htop).symm
    obtain ⟨g, hg, hgn, hge⟩ := (analytic_conserved D E S hx).analyticOrderAt_eq_natCast.mp hn
    rw [hn, ← Nat.cast_add]
    apply (analytic_physical D hx hs heq).analyticOrderAt_eq_natCast.mpr
    have hd : denominator D p r x ≠ 0 := (gram_unit _ hx).ne_zero
    refine ⟨fun y => coefficient p r S * g y ^ 2 / denominator D p r y,
      (analyticAt_const.mul (hg.pow 2)).div (analytic_denominator D p r x) hd,
      div_ne_zero (mul_ne_zero (coefficient_nonzero hs) (pow_ne_zero _ hgn)) hd, ?_⟩
    filter_upwards [h, hge] with y hy hz
    rw [hy, hz, pow_add, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
    ring

theorem even_order (D : Matrix ι κ ℂ) {x : ℝ} (hx : 0 < x) (hs : sites p r E S)
    (heq : E.card = S.card) : Even (analyticOrderAt (physical D p r E) x) :=
  ⟨_, multiplicity D hx hs heq⟩

end GHUX.AnalyticMinor
