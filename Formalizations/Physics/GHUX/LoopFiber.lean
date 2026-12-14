/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Closure of the triangle of phases

The phases are points of the unit circle. The transfer and the second phase are reconstructed from
the third. Continuity, uniqueness, separation by semicircles and the sign of the Jacobian on each
branch are proved.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

open Complex Set
noncomputable section

structure Sides where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ

variable (A : Sides)

namespace Sides
def G (x : ℝ) : ℝ :=
  (A.b x ^ 2 - A.a x ^ 2 - A.c x ^ 2) / (2 * A.a x * A.c x)
end Sides

def ZeroAt (x : ℝ) (v w : Circle) : Prop :=
  (A.a x : ℂ) + A.b x * (v : ℂ) + A.c x * (w : ℂ) = 0

def recover (x : ℝ) (w : Circle) : ℂ :=
  -((A.a x : ℂ) + A.c x * (w : ℂ)) / (A.b x : ℂ)

def jacobian (x : ℝ) (v w : Circle) : ℝ :=
  A.b x * A.c x * ((v : ℂ).re * (w : ℂ).im - (v : ℂ).im * (w : ℂ).re)

variable {A} {x l h s : ℝ} {v w : Circle}

theorem circle_sq (v : Circle) : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := by
  simpa only [sq, normSq_apply, one_mul] using
    ((normSq_eq_norm_sq (v : ℂ)).trans (by rw [Circle.norm_coe, one_pow]))

theorem norm_two (a c : ℝ) (w : Circle) :
    normSq ((a : ℂ) + c * (w : ℂ)) = a^2 + c^2 + 2*a*c*(w : ℂ).re := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  linear_combination c ^ 2 * circle_sq w

namespace ZeroAt
theorem solve (z : ZeroAt A x v w) (hb : A.b x ≠ 0) :
    (v : ℂ) = recover A x w := by
  unfold ZeroAt at z
  apply (eq_div_iff (show (A.b x : ℂ) ≠ 0 by exact_mod_cast hb)).mpr
  linear_combination z
end ZeroAt

theorem recover_iff (hac : 2 * A.a x * A.c x ≠ 0) (hb : A.b x ≠ 0) :
    normSq (recover A x w) = 1 ↔ A.G x = (w : ℂ).re := by
  rw [recover, normSq_div, normSq_neg, norm_two, normSq_ofReal, div_eq_iff (mul_ne_zero hb hb),
    Sides.G, div_eq_iff hac]
  constructor <;> intro e <;> linarith

namespace ZeroAt
theorem cosine (z : ZeroAt A x v w) (hac : 2 * A.a x * A.c x ≠ 0)
    (hb : A.b x ≠ 0) : A.G x = (w : ℂ).re := by
  rw [← recover_iff hac hb, ← z.solve hb, normSq_eq_norm_sq, Circle.norm_coe, one_pow]

theorem parts (z : ZeroAt A x v w) :
    A.a x + A.b x * (v : ℂ).re + A.c x * (w : ℂ).re = 0 ∧
    A.b x * (v : ℂ).im + A.c x * (w : ℂ).im = 0 := by
  unfold ZeroAt at z
  constructor
  · simpa using congrArg Complex.re z
  · simpa using congrArg Complex.im z

theorem index (z : ZeroAt A x v w) :
    jacobian A x v w = -A.a x * A.c x * (w : ℂ).im := by
  unfold jacobian
  linear_combination A.c x * (w : ℂ).im * z.parts.1 - A.c x * (w : ℂ).re * z.parts.2

theorem band (z : ZeroAt A x v w) (ha : 0 < s * A.a x)
    (hb : A.c x < A.b x) (hc : 0 < A.c x) : s * (v : ℂ).re < 0 := by
  have hw : (A.c x : ℂ) * (w : ℂ) = -((A.a x : ℂ) + A.b x * (v : ℂ)) := by
    unfold ZeroAt at z
    linear_combination z
  have g := congrArg normSq hw
  rw [map_mul, normSq_ofReal, normSq_eq_norm_sq (w : ℂ), Circle.norm_coe, one_pow,
    normSq_neg, norm_two] at g
  have neg : A.a x * (v : ℂ).re < 0 := by
    apply neg_of_mul_neg_left _ (show 0 ≤ A.b x by linarith)
    nlinarith [sq_nonneg (A.a x), mul_pos (sub_pos.mpr hb) (show 0 < A.b x + A.c x by linarith)]
  apply neg_of_mul_neg_left _ ha.le
  calc
    _ = s^2 * (A.a x * (v : ℂ).re) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (left_ne_zero_of_mul (ne_of_gt ha))) neg
end ZeroAt

structure Window (A : Sides) (l h s : ℝ) : Prop where
  bounds : l ≤ h
  left : A.G l ≤ -1
  right : 1 ≤ A.G h
  aSign : ∀ x ∈ Icc l h, 0 < s * A.a x
  bLarge : ∀ x ∈ Icc l h, A.c x < A.b x
  cPos : ∀ x ∈ Icc l h, 0 < A.c x
  ca : ContinuousOn A.a (Icc l h)
  cb : ContinuousOn A.b (Icc l h)
  cc : ContinuousOn A.c (Icc l h)
  mono : StrictMonoOn A.G (Icc l h)

namespace Window

variable (V : Window A l h s)
include V

theorem nonzero (hx : x ∈ Icc l h) : 2 * A.a x * A.c x ≠ 0 ∧ A.b x ≠ 0 :=
  ⟨mul_ne_zero (mul_ne_zero two_ne_zero (right_ne_zero_of_mul (V.aSign x hx).ne'))
      (V.cPos x hx).ne', ((V.cPos x hx).trans (V.bLarge x hx)).ne'⟩

theorem contG : ContinuousOn A.G (Icc l h) :=
  (((V.cb.pow 2).sub (V.ca.pow 2)).sub (V.cc.pow 2)).div
    ((continuousOn_const.mul V.ca).mul V.cc) (fun _ hx => (V.nonzero hx).1)

theorem unique (w : Circle) :
    ∃! p : ℝ × Circle, p.1 ∈ Icc l h ∧ ZeroAt A p.1 p.2 w := by
  have bound := abs_re_le_norm (w : ℂ)
  rw [Circle.norm_coe, abs_le] at bound
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc V.bounds V.contG
    (show (w : ℂ).re ∈ Icc (A.G l) (A.G h) from
      ⟨V.left.trans bound.1, bound.2.trans V.right⟩)
  obtain ⟨ha,hb⟩ := V.nonzero hx
  have nr := (recover_iff ha hb).mpr hg
  rw [normSq_eq_norm_sq] at nr
  have nn : ‖recover A x w‖ = 1 := by nlinarith [norm_nonneg (recover A x w)]
  let u : Circle := ⟨recover A x w, by
    change recover A x w ∈ Metric.sphere (0 : ℂ) 1
    simpa [Metric.mem_sphere] using nn⟩
  have zu : ZeroAt A x u w := by
    change (A.a x : ℂ) + A.b x * recover A x w + A.c x * (w : ℂ) = 0
    rw [recover, mul_div_cancel₀ _ (show (A.b x : ℂ) ≠ 0 by exact_mod_cast hb)]
    ring
  refine ⟨(x,u), ⟨hx,zu⟩, ?_⟩
  rintro ⟨y,v⟩ ⟨hy,hz⟩
  change y ∈ Icc l h at hy
  change ZeroAt A y v w at hz
  have e := hz.cosine (V.nonzero hy).1 (V.nonzero hy).2
  have ey := V.mono.injOn hy hx (e.trans hg.symm)
  subst y
  exact Prod.ext rfl (Circle.ext (hz.solve hb))

end Window
end
end GHUX.Loop
