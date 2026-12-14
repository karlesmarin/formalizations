/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopFiber

/-!
# The two projections and their angular lifts

On a window a continuous graph over the whole third phase is obtained. The lift of the second
phase is periodic because its image lies in an open semicircle. When oriented by the sign of the
Jacobian, the third phase gains a turn with sign equal to that of the first coefficient.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

open Complex Set Real
noncomputable section

variable {A : Sides} {l h s : ℝ}

namespace Window
variable (V : Window A l h s)

def pick (w : Circle) : ℝ × Circle := (V.unique w).exists.choose

theorem spec (w : Circle) :
    (V.pick w).1 ∈ Icc l h ∧ ZeroAt A (V.pick w).1 (V.pick w).2 w :=
  (V.unique w).exists.choose_spec

theorem value (w : Circle) : A.G (V.pick w).1 = (w : ℂ).re :=
  (V.spec w).2.cosine (V.nonzero (V.spec w).1).1 (V.nonzero (V.spec w).1).2

theorem confined (w : Circle) : s * ((V.pick w).2 : ℂ).re < 0 := by
  have hx := (V.spec w).1
  exact (V.spec w).2.band (V.aSign _ hx) (V.bLarge _ hx) (V.cPos _ hx)

theorem contFirst : Continuous (fun w => (V.pick w).1) := by
  let f : Circle → Icc l h := fun w => ⟨(V.pick w).1, (V.spec w).1⟩
  let g : Icc l h → ℝ := fun x => A.G x
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp V.contG
  have inj : Function.Injective g := fun x y e => Subtype.ext (V.mono.injOn x.2 y.2 e)
  have hc : Continuous f := by
    apply (hg.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    have e : g ∘ f = fun w : Circle => (w : ℂ).re := funext V.value
    rw [e]
    exact Complex.continuous_re.comp continuous_subtype_val
  exact continuous_subtype_val.comp hc

theorem contSecond : Continuous (fun w => ((V.pick w).2 : ℂ)) := by
  have e : (fun w => ((V.pick w).2 : ℂ)) = fun w => recover A (V.pick w).1 w :=
    funext fun w => (V.spec w).2.solve (V.nonzero (V.spec w).1).2
  rw [e]
  have sub : ∀ w, (V.pick w).1 ∈ Icc l h := fun w => (V.spec w).1
  have ha := Complex.continuous_ofReal.comp (V.ca.comp_continuous V.contFirst sub)
  have hb := Complex.continuous_ofReal.comp (V.cb.comp_continuous V.contFirst sub)
  have hc := Complex.continuous_ofReal.comp (V.cc.comp_continuous V.contFirst sub)
  refine (ha.add (hc.mul continuous_subtype_val)).neg.div hb ?_
  intro w
  change (A.b (V.pick w).1 : ℂ) ≠ 0
  exact_mod_cast (V.nonzero (sub w)).2

end Window

theorem exp_pi_eq : Circle.exp π = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

theorem halfLift (v : Circle → Circle) (hc : Continuous (fun w => (v w : ℂ)))
    (hs : s = 1 ∨ s = -1) (hm : ∀ w, s * (v w : ℂ).re < 0) :
    ∃ f : Circle → ℝ, Continuous f ∧ ∀ w, Circle.exp (f w) = v w := by
  rcases hs with rfl | rfl
  · have c : Continuous (fun w => (-(v w : ℂ)).arg) := by
      apply continuous_iff_continuousAt.mpr
      intro w
      exact (Complex.continuousAt_arg (x := -(v w : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [neg_re]; linarith [hm w])))).comp
        (f := fun u => -(v u : ℂ)) hc.neg.continuousAt
    refine ⟨fun w => π + (-(v w : ℂ)).arg, continuous_const.add c, fun w => ?_⟩
    rw [Circle.exp_add, exp_pi_eq, ← Circle.coe_neg, Circle.exp_arg, neg_mul_neg, one_mul]
  · refine ⟨fun w => (v w : ℂ).arg, ?_, fun _ => Circle.exp_arg _⟩
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (Complex.continuousAt_arg (x := (v w : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hm w])))).comp (f := fun u => (v u : ℂ)) hc.continuousAt

def turn (s t : ℝ) : Circle := Circle.exp (π + s*t)

theorem turn_periodic (hs : s = 1 ∨ s = -1) (t : ℝ) :
    turn s (t + 2*π) = turn s t := by
  unfold turn
  rw [mul_add, ← add_assoc, Circle.exp_add]
  rcases hs with rfl | rfl
  · rw [one_mul (2*π), Circle.exp_two_pi, mul_one]
  · rw [neg_one_mul (2*π), Circle.exp_neg, Circle.exp_two_pi, inv_one, mul_one]

theorem turn_surj (hs : s = 1 ∨ s = -1) : Function.Surjective (turn s) := by
  intro w
  refine ⟨s * ((w : ℂ).arg - π), ?_⟩
  unfold turn
  rw [show π + s*(s*((w : ℂ).arg - π)) = (w : ℂ).arg by rcases hs with rfl | rfl <;> ring]
  exact Circle.exp_arg _

theorem turn_xy (hs : s = 1 ∨ s = -1) (t : ℝ) :
    (turn s t : ℂ).re = -Real.cos t ∧ (turn s t : ℂ).im = -(s * Real.sin t) := by
  rw [turn, Circle.exp_add, exp_pi_eq, Circle.coe_mul, Circle.coe_neg, Circle.coe_one,
    Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [neg_one_mul, neg_re, neg_im, add_re, add_im, mul_re, mul_im]
  simp only [ofReal_re, ofReal_im, I_re, I_im]
  rcases hs with rfl | rfl <;> simp

/-- The angular coordinates are lifted to the real line. The first coordinate is transfer.
On the positive-index arc the transfer increases. The phase shifts include the fixed offset. -/
def Winding (A : Sides) (l h s δ : ℝ) : Prop :=
  ∃ X u v : ℝ → ℝ, Continuous X ∧ Continuous u ∧ Continuous v ∧
    (∀ t, X t ∈ Icc l h ∧ ZeroAt A (X t) (Circle.exp (u t)) (Circle.exp (v t - 2*δ))) ∧
    (∀ t, X (t + 2*π) = X t ∧ u (t + 2*π) = u t ∧ v (t + 2*π) = v t + s*(2*π)) ∧
    Function.Surjective (fun t => Circle.exp (v t - 2*δ)) ∧ StrictMonoOn X (Icc 0 π) ∧
    ∀ t ∈ Ioo 0 π, 0 < jacobian A (X t) (Circle.exp (u t)) (Circle.exp (v t - 2*δ))

namespace Window
theorem turns (V : Window A l h s) (hs : s = 1 ∨ s = -1) (δ : ℝ) :
    Winding A l h s δ := by
  obtain ⟨f,cf,ef⟩ := halfLift (fun w => (V.pick w).2) V.contSecond hs V.confined
  have ct : Continuous (turn s) :=
    Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  have ev : ∀ t, Circle.exp (π + s*t + 2*δ - 2*δ) = turn s t :=
    fun t => by rw [add_sub_cancel_right]; rfl
  refine ⟨fun t => (V.pick (turn s t)).1, fun t => f (turn s t), fun t => π + s*t + 2*δ,
    V.contFirst.comp ct, cf.comp ct, (continuous_const.add
      (continuous_const.mul continuous_id)).add continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [ev, ef]
    exact V.spec _
  · intro t
    dsimp only
    rw [turn_periodic hs]
    exact ⟨rfl, rfl, by ring⟩
  · simpa only [ev] using (turn_surj hs)
  · intro x hx y hy hxy
    have e := Real.strictAntiOn_cos hx hy hxy
    refine (V.mono.lt_iff_lt (V.spec _).1 (V.spec _).1).mp ?_
    rw [V.value, V.value, (turn_xy hs x).1, (turn_xy hs y).1]
    exact neg_lt_neg e
  · intro t ht
    rw [ev, ef, (V.spec (turn s t)).2.index, (turn_xy hs t).2]
    have hx := (V.spec (turn s t)).1
    have pos := mul_pos (mul_pos (V.aSign _ hx) (V.cPos _ hx))
      (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
    convert pos using 1
    ring
end Window

end
end GHUX.Loop
