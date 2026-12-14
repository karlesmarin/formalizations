/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Horner bounds with integers for the nominal point

The list of coefficients starts with the constant term. The evaluation, the derivative and a lower
bound by intervals without division are verified. A null upper endpoint designates a half-line.
On it, every accumulated coefficient that must still be multiplied is required to be nonnegative.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

namespace Poly
abbrev P := List ℤ

noncomputable def val (x : ℝ) : P → ℝ
  | [] => 0
  | a :: p => (a : ℝ) + x * val x p

def plus : P → P → P
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def minus (p : P) := p.map (fun x => -x)
def mulC (a : ℤ) (p : P) := p.map (fun x => a*x)
def prod : P → P → P
  | [], _ => []
  | a::p, q => plus (mulC a q) (0::prod p q)

def slope : P → P
  | [] => []
  | _::p => plus p (0::slope p)

theorem valPlus (x : ℝ) (p q : P) : val x (plus p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [plus, val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q =>
      rw [plus, val, val, val, ih, Int.cast_add]
      ring

theorem valMinus (x : ℝ) (p : P) : val x (minus p) = -val x p := by
  unfold minus
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    rw [List.map_cons, val, val, ih, Int.cast_neg]
    ring

theorem valMulC (x : ℝ) (a : ℤ) (p : P) : val x (mulC a p) = a * val x p := by
  unfold mulC
  induction p with
  | nil => simp [val]
  | cons b p ih =>
    rw [List.map_cons, val, val, ih, Int.cast_mul]
    ring

theorem valProd (x : ℝ) (p q : P) : val x (prod p q) = val x p * val x q := by
  induction p with
  | nil => simp [prod,val]
  | cons a p ih =>
    rw [prod, valPlus, valMulC, val, val, ih, Int.cast_zero]
    ring

theorem hasSlope (p : P) (x : ℝ) :
    HasDerivAt (fun y => val y p) (val x (slope p)) x := by
  induction p with
  | nil => simpa only [slope,val] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    simp only [slope, valPlus, val, Int.cast_zero, zero_add]
    simpa only [id_eq, one_mul, zero_add] using
      (hasDerivAt_const x (a : ℝ)).fun_add ((hasDerivAt_id x).fun_mul ih)

theorem continuousVal (p : P) : Continuous (fun x => val x p) :=
  continuous_iff_continuousAt.mpr fun x => (hasSlope p x).continuousAt

structure Bound where
  num : ℤ
  den : ℤ
  ok : Bool

def lower (l h d : ℤ) : P → Bound
  | [] => ⟨0, 1, true⟩
  | a::p =>
    let z := lower l h d p
    let r := if 0 ≤ z.num then l else h
    ⟨a * (d*z.den) + r*z.num, d*z.den, z.ok && (decide (0 ≤ z.num) || decide (0 < h))⟩

def certificate (l h d : ℤ) (p : P) : Bool :=
  let z := lower l h d p
  z.ok && decide (0 < z.num)

variable {l h d : ℤ} {x : ℝ}

theorem lower_spec (hd : 0 < (d : ℝ)) (hl : (l : ℝ) ≤ d*x) (hx : 0 ≤ x)
    (hh : 0 < h → d*x ≤ (h : ℝ)) (p : P) (ho : (lower l h d p).ok = true) :
    0 < ((lower l h d p).den : ℝ) ∧ ((lower l h d p).num : ℝ) ≤
      ((lower l h d p).den : ℝ) * val x p := by
  induction p with
  | nil => simp [lower,val]
  | cons a p ih =>
    simp only [lower, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ho
    obtain ⟨pos,low⟩ := ih ho.1
    let z := lower l h d p
    have step : (((if 0 ≤ z.num then l else h) : ℤ) : ℝ) * z.num ≤ (d*x) * z.num := by
      split
      · exact mul_le_mul_of_nonneg_right hl (by exact_mod_cast ‹0 ≤ z.num›)
      · have neg : z.num < 0 := lt_of_not_ge (by assumption)
        exact mul_le_mul_of_nonpos_right (hh (ho.2.resolve_left (not_le_of_gt neg)))
          (by exact_mod_cast neg.le)
    simp only [lower, val, Int.cast_add, Int.cast_mul]
    refine ⟨mul_pos hd pos, ?_⟩
    calc
      _ ≤ (a : ℝ) * (d * (z.den : ℝ)) + d * x * z.num := add_le_add le_rfl step
      _ ≤ (a : ℝ) * (d * (z.den : ℝ)) + d * x * (z.den * val x p) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left low (mul_nonneg hd.le hx))
      _ = _ := by dsimp [z]; ring

theorem certified (hd : 0 < (d : ℝ)) (hl : (l : ℝ) ≤ d*x) (hx : 0 ≤ x)
    (hh : 0 < h → d*x ≤ (h : ℝ)) {p : P} (test : certificate l h d p = true) :
    0 < val x p := by
  simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨pos,low⟩ := lower_spec hd hl hx hh p test.1
  have n : (0 : ℝ) < ((lower l h d p).num : ℝ) := by exact_mod_cast test.2
  exact pos_of_mul_pos_right (n.trans_le low) pos.le

end Poly
end GHUX.Loop
