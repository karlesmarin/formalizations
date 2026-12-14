/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Maximum of the kinematic factor in the physical region

K′ and the derivative of its sign factor H on 0<y<1 are computed. A Bernstein identity on each
half of the interval proves the strict monotonicity of H. An interior root of H is therefore the
unique maximum of K on 0≤y<1. This part uses no numerical approximations of the root.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Kinematic
noncomputable section
open Set Filter Real
open scoped Topology

def K (y : ℝ) :=
  6*y*(1+y^2) + (2*(1-y^2)*(3+2*y^2+3*y^4)/(1+y^2))*artanh y

def G (v : ℝ) := 3*v^3 + 4*v^2 - v + 2
def P (v : ℝ) := 27*v^5 + 80*v^4 - 172*v^3 - 26*v^2 + 33*v - 6
def H (y : ℝ) := (1+y^2)*(6*y^4+7*y^2+3)/(2*y*G (y^2)) - artanh y

variable {v y c : ℝ}

theorem g_pos (hv : v ∈ Icc 0 1) : 0 < G v := by
  have h := hv.1
  unfold G
  linarith only [hv.2,show 0 ≤ 3*v^3+4*v^2 by positivity]

theorem p_neg (hv : v ∈ Ioo 0 1) : P v < 0 := by
  rcases le_or_gt v (1/2) with h | h
  · let a := 2*v
    let b := 1-2*v
    have ha : 0 < a := mul_pos (by norm_num) hv.1
    have hb : 0 ≤ b := by unfold b; linarith
    have he : -32*P v = 192*b^5 + 432*a*b^4 + 16*a^2*b^3 + 64*a^3*b^2 +
        688*a^4*b + 373*a^5 := by unfold P a b; ring
    have hh : 0 < -32*P v := by rw [he]; positivity
    linarith
  · let a := 2*v-1
    let b := 2-2*v
    have ha : 0 < a := by unfold a; linarith
    have hb : 0 < b := by unfold b; linarith only [hv.2]
    have he : -32*P v = 373*b^5 + 3042*a*b^4 + 9480*a^2*b^3 + 13696*a^3*b^2 +
        8960*a^4*b + 2048*a^5 := by unfold P a b; ring
    have hh : 0 < -32*P v := by rw [he]; positivity
    linarith

theorem square_inside (hy : y ∈ Ioo 0 1) : y^2 ∈ Ioo (0:ℝ) 1 :=
  ⟨sq_pos_of_ne_zero hy.1.ne', by nlinarith only [hy.1,hy.2]⟩

theorem der_artanh (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1/(1-y^2)) y := by
  have h1 : 0 < 1+y := by linarith only [hy.1]
  have h2 : 0 < 1-y := sub_pos.mpr hy.2
  have hh := ((((hasDerivAt_id' y).const_add 1).div
    ((hasDerivAt_id' y).const_sub 1) h2.ne').log (div_pos h1 h2).ne').const_mul (1/2:ℝ)
  have he : Real.artanh =ᶠ[𝓝 y] fun x => 1/2 * log ((1+x)/(1-x)) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hz)
  have hm : 0 < 1-y^2 := by nlinarith only [hy.1,hy.2]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hh using 1
  simp only [Pi.div_apply]
  field_simp
  ring

private theorem der_square (y : ℝ) : HasDerivAt (fun x => x^2) (2*y) y := by
  convert (hasDerivAt_id' y).pow 2 using 1
  norm_num

private theorem der_fourth (y : ℝ) : HasDerivAt (fun x => x^4) (4*y^3) y := by
  convert (hasDerivAt_id' y).pow 4 using 1
  norm_num

private theorem der_g (v : ℝ) :
    HasDerivAt G (9*v^2+8*v-1) v := by
  have hd := (((((hasDerivAt_id' v).pow 3).const_mul 3).add
    ((der_square v).const_mul 4)).sub (hasDerivAt_id' v)).add_const 2
  convert hd using 1
  · rfl
  · norm_num; ring

theorem der_h (hy : y ∈ Ioo 0 1) :
    HasDerivAt H ((1+y^2)*P (y^2)/(2*y^2*(1-y^2)*G (y^2)^2)) y := by
  have h0 := hy.1
  have hv := square_inside hy
  have hg := g_pos (Ioo_subset_Icc_self hv)
  have hm := sub_pos.mpr hv.2
  have hn : 2*y*G (y^2) ≠ 0 := by positivity
  have hv' := der_square y
  have ha := (hv'.const_add 1).mul ((((der_fourth y).const_mul 6).add
    (hv'.const_mul 7)).add_const 3)
  have hb := ((hasDerivAt_id' y).const_mul 2).mul ((der_g (y^2)).comp y hv')
  have hd := (ha.div hb hn).sub (der_artanh ⟨by linarith only [h0],hy.2⟩)
  convert hd using 1
  · rfl
  · simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply]
    field_simp
    unfold G P
    ring

theorem der_k (hy : y ∈ Ioo 0 1) :
    HasDerivAt K (8*y*G (y^2)/(1+y^2)^2*H y) y := by
  have h0 := hy.1
  have hv := square_inside hy
  have hg := g_pos (Ioo_subset_Icc_self hv)
  have hm := sub_pos.mpr hv.2
  have hn : 1+y^2 ≠ 0 := by positivity
  have hv' := der_square y
  have ha := ((hasDerivAt_id' y).const_mul 6).mul (hv'.const_add 1)
  have hb := ((hv'.const_sub 1).const_mul 2).mul
    (((hv'.const_mul 2).const_add 3).add ((der_fourth y).const_mul 3))
  have hd := ha.add ((hb.div (hv'.const_add 1) hn).mul
    (der_artanh ⟨by linarith only [h0],hy.2⟩))
  convert hd using 1
  · rfl
  · simp only [Pi.add_apply,Pi.mul_apply,Pi.div_apply]
    unfold H
    field_simp
    unfold G
    ring

theorem h_strict : StrictAntiOn H (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun _ hx => (der_h hx).continuousAt.continuousWithinAt) ?_
  intro z hz
  have h : z ∈ Ioo 0 1 := interior_subset hz
  have hv := square_inside h
  have hp := g_pos (Ioo_subset_Icc_self hv)
  have hm := sub_pos.mpr hv.2
  rw [(der_h h).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (p_neg hv))
    (mul_pos (mul_pos (mul_pos (by norm_num) hv.1) hm) (sq_pos_of_ne_zero hp.ne'))

private theorem cont_k (hy : y ∈ Ico 0 1) : ContinuousAt K y := by
  have ha := (der_artanh (show y ∈ Ioo (-1) 1 from ⟨by linarith only [hy.1],hy.2⟩)).continuousAt
  have hn : 1+y^2 ≠ 0 := by positivity
  unfold K
  fun_prop

theorem global_max (hc : c ∈ Ioo 0 1) (hz : H c = 0)
    (hy : y ∈ Ico 0 1) (hne : y ≠ c) : K y < K c := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : StrictMonoOn K (Icc 0 c) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun _ hu => (cont_k ⟨hu.1,hu.2.trans_lt hc.2⟩).continuousWithinAt) ?_
      rw [interior_Icc]
      intro z hu
      have hv : z ∈ Ioo 0 1 := ⟨hu.1,hu.2.trans hc.2⟩
      have hg := g_pos (Ioo_subset_Icc_self (square_inside hv))
      have hh := hz.symm.trans_lt (h_strict hv hc hu.2)
      have hp := hu.1
      rw [(der_k hv).deriv]
      positivity
    exact hm ⟨hy.1,h.le⟩ ⟨hc.1.le,le_rfl⟩ h
  · have hm : StrictAntiOn K (Ico c 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
        (fun _ hu => (cont_k ⟨hc.1.le.trans hu.1,hu.2⟩).continuousWithinAt) ?_
      rw [interior_Ico]
      intro z hu
      have hv : z ∈ Ioo 0 1 := ⟨hc.1.trans hu.1,hu.2⟩
      have hg := g_pos (Ioo_subset_Icc_self (square_inside hv))
      have hh := (h_strict hc hv hu.1).trans_eq hz
      have hp := hv.1
      rw [(der_k hv).deriv]
      exact mul_neg_of_pos_of_neg (by positivity) hh
    exact hm ⟨le_rfl,hc.2⟩ ⟨h.le,hy.2⟩ h

end
end GHUX.Kinematic
