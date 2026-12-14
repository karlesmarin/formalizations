/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BandPair

/-!
# Derivatives and order of the level equation

The normalized polynomial equation Z=0 is equivalent to the level H=T when x>0 and the product of
denominators is positive. In this region the analytic multiplicity is computed, and it is proved
that L=x²H′ increases on the left, that H decreases in the middle and that L/Y decreases on the
right, with strict signs of the derivatives.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Band
noncomputable section
open Set Filter
open scoped Topology

variable {t x T : ℝ} {v w : Coeff}

def K (v w : Coeff) := v.k*w.k
def Y (t : ℝ) (v w : Coeff) (x : ℝ) := K v w*(R t v x*R t w x)
def Y₁ (t : ℝ) (v w : Coeff) (x : ℝ) :=
  K v w*(R₁ t v x*R t w x + R t v x*R₁ t w x)
def H (t : ℝ) (v w : Coeff) (x : ℝ) := Y t v w x/x
def L (t : ℝ) (v w : Coeff) (x : ℝ) := x*Y₁ t v w x - Y t v w x
def M (t : ℝ) (v w : Coeff) (x : ℝ) := Φ t v x + Φ t w x - 1
def F (t : ℝ) (v w : Coeff) (x : ℝ) := x*(D t v x*D t w x)
def Z (t : ℝ) (v w : Coeff) (T x : ℝ) := K v w*(A v x*A w x) - T*F t v w x

def Safe (t : ℝ) (v w : Coeff) (x : ℝ) := 0 < x ∧ 0 < D t v x*D t w x

theorem k_pos (g : Chart t v w) : 0 < K v w := mul_pos g.left.k g.right.k

theorem safe_args (h : Safe t v w x) : D t v x ≠ 0 ∧ D t w x ≠ 0 :=
  mul_ne_zero_iff.mp h.2.ne'

theorem f_pos (h : Safe t v w x) : 0 < F t v w x := mul_pos h.1 h.2

theorem safe_near (h : Safe t v w x) : ∀ᶠ y in 𝓝 x, Safe t v w y := by
  have hc : ContinuousAt (fun y => D t v y*D t w y) x :=
    (derD t v x).continuousAt.mul (derD t w x).continuousAt
  exact (eventually_gt_nhds h.1).and (hc.eventually (eventually_gt_nhds h.2))

theorem level_eq (h : Safe t v w x) (T : ℝ) :
    Z t v w T x = (H t v w x - T)*F t v w x := by
  obtain ⟨hd,he⟩ := safe_args h
  have hx := h.1.ne'
  unfold Z H F Y R
  field_simp

theorem level_iff (h : Safe t v w x) : Z t v w T x = 0 ↔ H t v w x = T := by
  rw [level_eq h, mul_eq_zero, or_iff_left (f_pos h).ne', sub_eq_zero]

theorem level_lt (h : Safe t v w x) : Z t v w T x < 0 ↔ H t v w x < T := by
  rw [level_eq h, ← sub_neg (a := H t v w x)]
  exact ⟨fun hz => neg_of_mul_neg_left hz (f_pos h).le,
    fun hz => mul_neg_of_neg_of_pos hz (f_pos h)⟩

theorem level_gt (h : Safe t v w x) : 0 < Z t v w T x ↔ T < H t v w x := by
  rw [level_eq h, ← sub_pos (a := H t v w x)]
  exact ⟨fun hz => pos_of_mul_pos_left hz (f_pos h).le,
    fun hz => mul_pos hz (f_pos h)⟩

theorem derY (h : Safe t v w x) : HasDerivAt (Y t v w) (Y₁ t v w x) x :=
  ((derR (safe_args h).1).mul (derR (safe_args h).2)).const_mul (K v w)

theorem derH (h : Safe t v w x) : HasDerivAt (H t v w) (L t v w x/x^2) x := by
  have hd := (derY h).div (hasDerivAt_id' x) h.1.ne'
  convert hd using 1
  · rfl
  · unfold L; ring

theorem Z_cont (t : ℝ) (v w : Coeff) (T : ℝ) : Continuous (Z t v w T) := by
  unfold Z F D A J
  fun_prop

theorem H_analytic (h : Safe t v w x) : AnalyticAt ℝ (H t v w) x := by
  have hu : ∀ u : Coeff, D t u x ≠ 0 → AnalyticAt ℝ (R t u) x := by
    intro u hd
    apply AnalyticAt.div (f := A u) (g := D t u)
    · unfold A; fun_prop
    · unfold D A J; fun_prop
    · exact hd
  exact (analyticAt_const.mul ((hu v (safe_args h).1).mul
    (hu w (safe_args h).2))).div analyticAt_id h.1.ne'

theorem order_identity (h : Safe t v w x) (hz : Z t v w T x = 0) :
    analyticOrderAt (Z t v w T) x = analyticOrderAt (deriv (H t v w)) x + 1 := by
  have ha := H_analytic h
  have hf : AnalyticAt ℝ (F t v w) x := by unfold F D A J; fun_prop
  have he : Z t v w T =ᶠ[𝓝 x] (fun y => H t v w y - H t v w x) * F t v w := by
    filter_upwards [safe_near h] with y hy
    rw [Pi.mul_apply, level_eq hy, (level_iff h).mp hz]
  have hg : AnalyticAt ℝ (fun y => H t v w y - H t v w x) x := ha.sub analyticAt_const
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hg hf,
    hf.analyticOrderAt_eq_zero.mpr (f_pos h).ne', add_zero, ha.analyticOrderAt_deriv_add_one]

theorem order_simple (h : Safe t v w x) (hz : Z t v w T x = 0)
    (hl : L t v w x ≠ 0) : analyticOrderAt (Z t v w T) x = 1 := by
  have hp : deriv (H t v w) x ≠ 0 := by
    rw [(derH h).deriv]
    exact div_ne_zero hl (pow_ne_zero _ h.1.ne')
  rw [order_identity h hz, analyticOrderAt_eq_zero.mpr (Or.inr hp),zero_add]

theorem order_double (h : Safe t v w x) (hz : Z t v w T x = 0)
    (hl : L t v w x = 0) {d : ℝ} (hd : HasDerivAt (L t v w) d x) (hn : d ≠ 0) :
    analyticOrderAt (Z t v w T) x = 2 := by
  have hy : deriv (H t v w) x = 0 := by rw [(derH h).deriv,hl,zero_div]
  have hi := hd.div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 h.1.ne')
  have he : deriv (H t v w) =ᶠ[𝓝 x] L t v w / (fun y => y) ^ 2 := by
    filter_upwards [safe_near h] with y hy'
    exact (derH hy').deriv
  have hv : deriv (deriv (H t v w)) x ≠ 0 := by
    rw [he.deriv_eq,hi.deriv,hl,zero_mul,sub_zero]
    exact div_ne_zero (mul_ne_zero hn (pow_ne_zero _ h.1.ne'))
      (pow_ne_zero _ (pow_ne_zero _ h.1.ne'))
  rw [order_identity h hz,
    (H_analytic h).deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hy hv,one_add_one_eq_two]

theorem left_sign (g : Chart t v w) (hx : x ∈ Ioo 0 g.l) :
    D t v x < 0 ∧ D t w x < 0 ∧ A v x < 0 ∧ A w x < 0 := by
  have hm := hx.2.trans_le g.lm
  have ha := hm.trans g.ma
  exact ⟨D_before g.ht g.left g.pl hx.1.le hx.2,
    D_before g.ht g.right g.pm hx.1.le hm,A_before g.left g.za hx.1.le ha,
    A_before g.right g.zb hx.1.le (ha.trans g.ab)⟩

theorem middle_sign (g : Chart t v w) (hx : x ∈ Ioo g.m g.a) :
    0 < D t v x ∧ 0 < D t w x ∧ A v x < 0 ∧ A w x < 0 := by
  have hx0 := g.pm.nonneg.trans hx.1.le
  exact ⟨D_after g.ht g.left g.pl (g.lm.trans_lt hx.1),
    D_after g.ht g.right g.pm hx.1,A_before g.left g.za hx0 hx.2,
    A_before g.right g.zb hx0 (hx.2.trans g.ab)⟩

theorem right_sign (g : Chart t v w) (hx : g.b < x) :
    0 < D t v x ∧ 0 < D t w x ∧ 0 < A v x ∧ 0 < A w x := by
  have hm := g.ma.trans (g.ab.trans hx)
  exact ⟨D_after g.ht g.left g.pl (g.lm.trans_lt hm),
    D_after g.ht g.right g.pm hm,A_after g.left g.za (a_pos g).le (g.ab.trans hx),
    A_after g.right g.zb (b_pos g).le hx⟩

theorem safe_left (g : Chart t v w) (hx : x ∈ Ioo 0 g.l) : Safe t v w x :=
  ⟨hx.1,mul_pos_of_neg_of_neg (left_sign g hx).1 (left_sign g hx).2.1⟩

theorem safe_middle (g : Chart t v w) (hx : x ∈ Ioo g.m g.a) : Safe t v w x :=
  ⟨g.pm.nonneg.trans_lt hx.1,mul_pos (middle_sign g hx).1 (middle_sign g hx).2.1⟩

theorem safe_right (g : Chart t v w) (hx : g.b < x) : Safe t v w x :=
  ⟨(b_pos g).trans hx,mul_pos (right_sign g hx).1 (right_sign g hx).2.1⟩

theorem left_Y (g : Chart t v w) (hx : x ∈ Ioo 0 g.l) : K v w < Y t v w x := by
  obtain ⟨hd,he,_⟩ := left_sign g hx
  have h1 := r_lower g.ht g.left hx.1.le hd
  have h2 := r_lower g.ht g.right hx.1.le he
  unfold Y
  exact lt_mul_of_one_lt_right (k_pos g) (one_lt_mul_of_lt_of_le h1 h2.le)

theorem right_Y (g : Chart t v w) (hx : g.b < x) : 0 < Y t v w x ∧ Y t v w x < K v w := by
  obtain ⟨hd,he,ha,hb⟩ := right_sign g hx
  have hx0 := (safe_right g hx).1.le
  have h1 := r_upper g.ht g.left hx0 hd
  have h2 := r_upper g.ht g.right hx0 he
  have h3 : 0 < R t v x := div_pos ha hd
  have h4 : 0 < R t w x := div_pos hb he
  exact ⟨mul_pos (k_pos g) (mul_pos h3 h4),mul_lt_of_lt_one_right (k_pos g)
    ((mul_lt_of_lt_one_right h3 h2).trans h1)⟩

theorem left_rising (g : Chart t v w) (hx : x ∈ Ioo 0 g.l) :
    ∃ d : ℝ, HasDerivAt (L t v w) d x ∧ 0 < d := by
  obtain ⟨hd,he,ha,hb⟩ := left_sign g hx
  obtain ⟨c,hc,hc'⟩ := r₁_increases g.ht g.left hx.1.le ha hd
  obtain ⟨d,hz,hz'⟩ := r₁_increases g.ht g.right hx.1.le hb he
  have h1 := r₁_pos g.ht g.left hx.1.le hd.ne
  have h2 := r₁_pos g.ht g.right hx.1.le he.ne
  have h3 : 0 < R t v x := div_pos_of_neg_of_neg ha hd
  have h4 : 0 < R t w x := div_pos_of_neg_of_neg hb he
  have hy : HasDerivAt (Y₁ t v w)
      (K v w*((c*R t w x+R₁ t v x*R₁ t w x)+(R₁ t v x*R₁ t w x+R t v x*d))) x :=
    ((hc.mul (derR he.ne)).add ((derR hd.ne).mul hz)).const_mul _
  refine ⟨_, ((hasDerivAt_id' x).mul hy).sub (derY (safe_left g hx)), ?_⟩
  rw [one_mul,add_sub_cancel_left]
  have hk := k_pos g
  exact mul_pos hx.1 (by positivity)

theorem middle_falling (g : Chart t v w) (hx : x ∈ Ioo g.m g.a) : L t v w x < 0 := by
  obtain ⟨hd,he,ha,hb⟩ := middle_sign g hx
  have hx0 := (safe_middle g hx).1
  have h1 := r₁_pos g.ht g.left hx0.le hd.ne'
  have h2 := r₁_pos g.ht g.right hx0.le he.ne'
  have h3 : R t v x < 0 := div_neg_of_neg_of_pos ha hd
  have h4 : R t w x < 0 := div_neg_of_neg_of_pos hb he
  have hy : 0 < Y t v w x := mul_pos (k_pos g) (mul_pos_of_neg_of_neg h3 h4)
  have hy' : Y₁ t v w x < 0 := mul_neg_of_pos_of_neg (k_pos g)
    (add_neg (mul_neg_of_pos_of_neg h1 h4) (mul_neg_of_neg_of_pos h3 h2))
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hx0 hy').trans hy)

theorem right_falling (g : Chart t v w) (hx : g.b < x) :
    ∃ d : ℝ, HasDerivAt (M t v w) d x ∧ d < 0 := by
  obtain ⟨hd,he,ha,hb⟩ := right_sign g hx
  have hx0 := (safe_right g hx).1
  obtain ⟨c,hc,hc'⟩ := phi_decreases g.ht g.left hx0 ha hd
  obtain ⟨d,hz,hz'⟩ := phi_decreases g.ht g.right hx0 hb he
  exact ⟨_,(hc.add hz).sub_const 1,add_neg hc' hz'⟩

theorem right_factor (g : Chart t v w) (hx : g.b < x) :
    L t v w x = Y t v w x * M t v w x := by
  obtain ⟨hd,he,ha,hb⟩ := right_sign g hx
  have hx0 := (safe_right g hx).1.le
  have h1 := elasticity g.left hx0 ha hd
  have h2 := elasticity g.right hx0 hb he
  unfold L Y₁ Y M
  linear_combination K v w * R t w x * h1 + K v w * R t v x * h2

theorem right_zero (g : Chart t v w) (hx : g.b < x) (h : M t v w x = 0) :
    ∃ d : ℝ, HasDerivAt (L t v w) d x ∧ d < 0 := by
  obtain ⟨d,hd,hd'⟩ := right_falling g hx
  have hh := (derY (safe_right g hx)).mul hd
  rw [h,mul_zero,zero_add] at hh
  refine ⟨_,hh.congr_of_eventuallyEq ?_,mul_neg_of_pos_of_neg (right_Y g hx).1 hd'⟩
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact right_factor g hy

end
end GHUX.Band
