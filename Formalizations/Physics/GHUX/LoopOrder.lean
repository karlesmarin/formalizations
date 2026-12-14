/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopFiber
public import Formalizations.Physics.GHUX.LoopGrowth

/-!
# From the integer certificate to strict monotonicity

The identity of the derivative of the ratio G, the continuity and the direction of the
inequalities at the four outer endpoints are verified.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

namespace Poly
open Set

noncomputable def sides (a b c : P) : Sides :=
  ⟨fun x => val x a, fun x => val x b, fun x => val x c⟩

theorem cosineEq (a b c : P) :
    (sides a b c).G = fun x => val x (cosineTop a b c) / val x (cosineBot a c) := by
  funext x
  simp only [sides, Sides.G, cosineTop, cosineBot, valPlus, valMinus, valMulC,
    valProd, Int.cast_ofNat]
  congr 1 <;> ring

theorem slopeRatio (p q : P) {x : ℝ} (hd : val x q ≠ 0) :
    HasDerivAt (fun y => val y p / val y q) (val x (wr p q) / val x q ^ 2) x := by
  rw [wr, valPlus, valProd, valMinus, valProd, ← sub_eq_add_neg]
  exact (hasSlope p x).fun_div (hasSlope q x) hd

theorem increasing {a b c : P} {l h : ℝ}
    (hn : ∀ x ∈ Icc l h, val x a ≠ 0 ∧ val x c ≠ 0)
    (hg : ∀ x ∈ Icc l h, 0 < val x (growth a b c)) :
    StrictMonoOn (sides a b c).G (Icc l h) := by
  have den : ∀ x ∈ Icc l h, val x (cosineBot a c) ≠ 0 := by
    intro x hx
    rw [cosineBot, valMulC, valProd, Int.cast_ofNat]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (hn x hx).1 (hn x hx).2)
  rw [cosineEq]
  apply strictMonoOn_of_deriv_pos (convex_Icc l h)
  · exact (continuousVal _).continuousOn.div (continuousVal _).continuousOn den
  · intro x hi
    have hx : x ∈ Icc l h := interior_subset hi
    rw [(slopeRatio _ _ (den x hx)).deriv]
    exact div_pos (hg x hx) (sq_pos_of_ne_zero (den x hx))

end Poly

variable {A : Sides} {x : ℝ}

theorem leftA (p : 0 < A.a x) (q : 0 < A.c x)
    (m : |A.b x| + |A.c x| < A.a x) : A.G x ≤ -1 := by
  rw [Sides.G, div_le_iff₀ (by positivity)]
  have k : |A.b x| ≤ A.a x - A.c x := by linarith [le_abs_self (A.c x)]
  nlinarith [sq_le_sq.mpr (k.trans (le_abs_self _))]

theorem rightB (p : 0 < A.a x) (q : 0 < A.c x)
    (m : |A.a x| + |A.c x| < A.b x) : 1 ≤ A.G x := by
  rw [Sides.G, le_div_iff₀ (by positivity)]
  have k : |A.a x + A.c x| ≤ A.b x := (abs_add_le ..).trans m.le
  nlinarith [sq_le_sq.mpr (k.trans (le_abs_self _))]

theorem leftB (p : A.a x < 0) (q : 0 < A.c x)
    (m : |A.a x| + |A.c x| < A.b x) : A.G x ≤ -1 := by
  rw [Sides.G, div_le_iff_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos p) q)]
  have k : |A.a x - A.c x| ≤ A.b x := (abs_sub ..).trans m.le
  nlinarith [sq_le_sq.mpr (k.trans (le_abs_self _))]

theorem rightA (p : A.a x < 0) (q : 0 < A.c x)
    (m : |A.b x| + |A.c x| < -A.a x) : 1 ≤ A.G x := by
  rw [Sides.G, le_div_iff_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos p) q)]
  have k : |A.b x| ≤ -(A.a x + A.c x) := by linarith [le_abs_self (A.c x)]
  nlinarith [sq_le_sq.mpr (k.trans (neg_le_abs _))]

end GHUX.Loop
