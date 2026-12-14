/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopGrowth
public import Formalizations.Physics.GHUX.LoopLift

/-!
# Separation of the five transfer sectors

The signs on the outer intervals are deduced from four bounds per interval, one for each choice of
signs. On the two windows the sign of the first side and the inequality b > c > 0 are certified.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

namespace Poly

def strong (l h d : ℤ) (a b c : P) : Bool :=
  certificate l h d (plus a (plus b c)) &&
  certificate l h d (plus a (plus b (minus c))) &&
  certificate l h d (plus a (plus (minus b) c)) &&
  certificate l h d (plus a (plus (minus b) (minus c)))

def good (l h d : ℤ) (a b c : P) : Bool :=
  certificate l h d a && certificate l h d (plus b (minus c)) && certificate l h d c

structure Cell (l h d : ℤ) (x : ℝ) : Prop where
  den : 0 < (d : ℝ)
  lo : (l : ℝ) ≤ d*x
  nonneg : 0 ≤ x
  hi : 0 < h → d*x ≤ (h : ℝ)

variable {l h d : ℤ} {x : ℝ} {a b c : P}

theorem dominant (box : Cell l h d x) (t : strong l h d a b c = true) :
    |val x b| + |val x c| < val x a := by
  simp only [strong, Bool.and_eq_true] at t
  have one := certified box.den box.lo box.nonneg box.hi t.1.1.1
  have two := certified box.den box.lo box.nonneg box.hi t.1.1.2
  have three := certified box.den box.lo box.nonneg box.hi t.1.2
  have four := certified box.den box.lo box.nonneg box.hi t.2
  simp only [valPlus,valMinus] at one two three four
  rw [abs_eq_max_neg, abs_eq_max_neg, ← max_add_add_right]
  simp only [← max_add_add_left, max_lt_iff]
  constructor <;> constructor <;> linarith

theorem sideSigns (box : Cell l h d x) (t : good l h d a b c = true) :
    0 < val x a ∧ val x c < val x b ∧ 0 < val x c := by
  simp only [good,Bool.and_eq_true] at t
  refine ⟨certified box.den box.lo box.nonneg box.hi t.1.1, ?_,
    certified box.den box.lo box.nonneg box.hi t.2⟩
  have u := certified box.den box.lo box.nonneg box.hi t.1.2
  rw [valPlus,valMinus] at u
  linarith

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem before : strong 0 243049 (10^34) aList bList cList = true := by decide +kernel
theorem between : strong 256036 (6724 * 10^28) (10^34) bList aList cList = true :=
  by decide +kernel
theorem after : strong 3249 0 250000 (minus aList) bList cList = true := by decide +kernel
theorem lowGood : good 243049 256036 (10^34) aList bList cList = true := by decide +kernel
theorem highGood : good 1681 3249 250000 (minus aList) bList cList = true :=
  by decide +kernel

noncomputable section
open Set

def nominal : Sides :=
  ⟨fun x => val x aList, fun x => val x bList, fun x => val x cList⟩

def L : ℝ := 243049 / 10^34
def M : ℝ := 256036 / 10^34
def R : ℝ := 1681 / 250000
def S : ℝ := 3249 / 250000

theorem placed : 0 < L ∧ L < M ∧ M < R ∧ R < S := by norm_num [L,M,R,S]

theorem lowCell (hx : x ∈ Icc L M) : Cell 243049 256036 (10^34) x := by
  obtain ⟨l₁,h₁⟩ := hx
  unfold L at l₁
  unfold M at h₁
  constructor <;> norm_num <;> linarith

theorem highCell (hx : x ∈ Icc R S) : Cell 1681 3249 250000 x := by
  obtain ⟨l₁,h₁⟩ := hx
  unfold R at l₁
  unfold S at h₁
  constructor <;> norm_num <;> linarith

theorem early (hx : 0 ≤ x) (hl : x ≤ L) :
    |nominal.b x| + |nominal.c x| < nominal.a x := by
  apply dominant _ before
  unfold L at hl
  constructor <;> norm_num <;> linarith

theorem middle (hm : M ≤ x) (hr : x ≤ R) :
    |nominal.a x| + |nominal.c x| < nominal.b x := by
  apply dominant _ between
  unfold M at hm
  unfold R at hr
  constructor <;> norm_num <;> linarith

theorem late (hs : S ≤ x) : |nominal.b x| + |nominal.c x| < -nominal.a x := by
  have cell : Cell 3249 0 250000 x := by
    unfold S at hs
    constructor <;> norm_num <;> linarith
  have t := dominant cell after
  rw [valMinus] at t
  exact t

end
end Poly
end GHUX.Loop
