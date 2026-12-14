/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopOrder
public import Formalizations.Physics.GHUX.LoopRegions

/-!
# Two windows of triangles and no outer zero

The certificates of the nominal point and the analytic formulas are combined. The rational
intervals are trimmed at the points where G takes the values −1 and 1. The triangle inequality
excludes the other three zones.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

open Set
noncomputable section

namespace Poly

theorem signsLow (x : ℝ) (hx : x ∈ Icc L M) :
    0 < nominal.a x ∧ nominal.c x < nominal.b x ∧ 0 < nominal.c x :=
  sideSigns (lowCell hx) lowGood

theorem signsHigh (x : ℝ) (hx : x ∈ Icc R S) :
    nominal.a x < 0 ∧ nominal.c x < nominal.b x ∧ 0 < nominal.c x := by
  have t := sideSigns (highCell hx) highGood
  rw [valMinus, neg_pos] at t
  exact t

theorem firstWindow : Window nominal L M 1 := by
  obtain ⟨hl,hm,hr,_⟩ := placed
  have g := signsLow L (left_mem_Icc.mpr hm.le)
  have f := signsLow M (right_mem_Icc.mpr hm.le)
  refine ⟨hm.le, leftA g.1 g.2.2 (early hl.le le_rfl),
    rightB f.1 f.2.2 (middle le_rfl hr.le), ?_, fun x hx => (signsLow x hx).2.1,
    fun x hx => (signsLow x hx).2.2, (continuousVal aList).continuousOn,
    (continuousVal bList).continuousOn, (continuousVal cList).continuousOn, ?_⟩
  · intro x hx
    rw [one_mul]
    exact (signsLow x hx).1
  · apply increasing (a := aList) (b := bList) (c := cList)
    · exact fun x hx => ⟨(signsLow x hx).1.ne', (signsLow x hx).2.2.ne'⟩
    · intro x hx
      have box := lowCell hx
      exact certified box.den box.lo box.nonneg box.hi lowGrowth

theorem secondWindow : Window nominal R S (-1) := by
  obtain ⟨_,_,hr,hs⟩ := placed
  have g := signsHigh R (left_mem_Icc.mpr hs.le)
  have f := signsHigh S (right_mem_Icc.mpr hs.le)
  refine ⟨hs.le, leftB g.1 g.2.2 (middle hr.le le_rfl),
    rightA f.1 f.2.2 (late le_rfl), ?_, fun x hx => (signsHigh x hx).2.1,
    fun x hx => (signsHigh x hx).2.2, (continuousVal aList).continuousOn,
    (continuousVal bList).continuousOn, (continuousVal cList).continuousOn, ?_⟩
  · intro x hx
    rw [neg_one_mul, neg_pos]
    exact (signsHigh x hx).1
  · apply increasing (a := aList) (b := bList) (c := cList)
    · exact fun x hx => ⟨(signsHigh x hx).1.ne, (signsHigh x hx).2.2.ne'⟩
    · intro x hx
      have box := highCell hx
      exact certified box.den box.lo box.nonneg box.hi highGrowth

end Poly

variable {A : Sides} {x y l h s : ℝ} {v w : Circle}

namespace ZeroAt
theorem triangle (z : ZeroAt A x v w) :
    |A.a x| ≤ |A.b x| + |A.c x| ∧ |A.b x| ≤ |A.a x| + |A.c x| := by
  unfold ZeroAt at z
  constructor
  · have e : (A.a x : ℂ) = -((A.b x : ℂ) * v + A.c x * (w : ℂ)) := by linear_combination z
    have d := norm_add_le ((A.b x : ℂ) * v) ((A.c x : ℂ) * w)
    rw [← norm_neg, ← e, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs] at d
    exact d
  · have e : (A.b x : ℂ) * v = -((A.a x : ℂ) + A.c x * (w : ℂ)) := by linear_combination z
    have d := norm_add_le (A.a x : ℂ) ((A.c x : ℂ) * w)
    rw [← norm_neg, ← e, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs] at d
    exact d

open Poly
theorem location (z : ZeroAt nominal x v w) (hx : 0 < x) :
    x ∈ Icc L M ∨ x ∈ Icc R S := by
  have zl := z.triangle.1
  have zr := z.triangle.2
  have ll : L < x := by
    by_contra! h
    exact (early hx.le h).not_ge ((le_abs_self _).trans zl)
  have ss : x < S := by
    by_contra! h
    exact (late h).not_ge ((neg_le_abs _).trans zl)
  rcases le_total x M with hm | hm
  · exact Or.inl ⟨ll.le, hm⟩
  right
  refine ⟨?_, ss.le⟩
  by_contra! h
  exact (middle hm h.le).not_ge ((le_abs_self _).trans zr)

end ZeroAt

namespace Window
variable (V : Window A l h s)
include V

theorem trim :
    ∃ i j : ℝ, l ≤ i ∧ i < j ∧ j ≤ h ∧ A.G i = -1 ∧ A.G j = 1 ∧
      Window A i j s ∧
      ∀ x ∈ Icc l h, ∀ v w, ZeroAt A x v w → x ∈ Icc i j := by
  let i := (V.pick (-1)).1
  let j := (V.pick 1).1
  have hi : i ∈ Icc l h := (V.spec (-1)).1
  have hj : j ∈ Icc l h := (V.spec 1).1
  have ei : A.G i = -1 := by unfold i; rw [V.value, Circle.coe_neg, Circle.coe_one]; simp
  have ej : A.G j = 1 := by unfold j; rw [V.value, Circle.coe_one]; simp
  have ij := (V.mono.lt_iff_lt hi hj).mp (by rw [ei,ej]; norm_num)
  have sub : Icc i j ⊆ Icc l h := Icc_subset_Icc hi.1 hj.2
  refine ⟨i,j,hi.1,ij,hj.2,ei,ej,⟨ij.le,ei.le,ej.ge,fun x hx => V.aSign x (sub hx),
    fun x hx => V.bLarge x (sub hx), fun x hx => V.cPos x (sub hx),
    V.ca.mono sub,V.cb.mono sub,V.cc.mono sub,V.mono.mono sub⟩, ?_⟩
  intro x hx v w z
  have hw := Complex.abs_re_le_norm (w : ℂ)
  rw [Circle.norm_coe, abs_le, ← z.cosine (V.nonzero hx).1 (V.nonzero hx).2, ← ei] at hw
  exact ⟨(V.mono.le_iff_le hi hx).mp hw.1,(V.mono.le_iff_le hx hj).mp (hw.2.trans ej.ge)⟩

end Window
end
end GHUX.Loop
