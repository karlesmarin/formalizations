/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Propagator
public import Formalizations.Physics.GHUX.RingZeros
public import Formalizations.Physics.GHUX.Sparse
public import Mathlib.Data.Fin.VecNotation

/-!
# The four determinants of the ring from its edges

The rectangular 7 by 6 matrix fixes the 1/4 link and the negative real holonomy. The determinants
of the four submatrices needed in T17 and T18 are evaluated. The lists of indices are permutations
of the complements and each Laplace expansion is checked by definitional reduction. Only their
squares are used afterwards.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.RingMatrix
noncomputable section
open Matrix GHUX.Sparse GHUX.Propagator GHUX.Minors

abbrev Site := Fin 7 ⊕ Fin 6

/-- The nonzero positions of D. The last row has the twisted edge +t. -/
def bond (m t q r : ℂ) (i : Fin 7) (j : Fin 6) : Option ℂ :=
  match i.val, j.val with
  | 0, 0 => some m
  | 1, 0 => some (1/4)
  | 1, 1 => some r
  | 2, 0 => some q
  | 2, 1 => some 2
  | 2, 2 => some (-t)
  | 3, 2 => some 2
  | 3, 3 => some (-t)
  | 4, 3 => some 2
  | 4, 4 => some (-t)
  | 5, 4 => some 2
  | 5, 5 => some (-t)
  | 6, 5 => some 2
  | 6, 1 => some t
  | _, _ => none

def coupling (m t q r : ℝ) : Matrix (Fin 7) (Fin 6) ℂ :=
  Matrix.of fun i j => value (bond m t q r i j)

def slot (m t q r z : ℂ) : Site → Site → Option ℂ
  | .inl i, .inl j => if i = j then some z else none
  | .inl i, .inr j => bond m t q r i j
  | .inr j, .inl i => bond m t q r i j
  | .inr i, .inr j => if i = j then some z else none

private theorem slot_value (m t q r x : ℝ) (i j : Site) :
    value (slot m t q r (shift x) i j) = crossing (coupling m t q r) x i j := by
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j <;> simp [value,slot,crossing,h]
  · rfl
  · fin_cases i <;> fin_cases j <;>
      norm_num [value,slot,crossing,coupling,bond,Matrix.conjTranspose_apply]
  · by_cases h : i = j <;> simp [value,slot,crossing,h]

def E : Finset Site := {Sum.inl 0}
def I : Finset Site := {Sum.inl 4}
def J : Finset Site := {Sum.inr 3}

def uPoly (t q r z : ℂ) :=
  let x := -(z^2)
  let c := r*(2*q*r-1)*((x+4)^2+t^2*x) + 2*q*x*((x+(4+t^2))^2-4*t^2)
  2*c - t*(8*q*x*(x+(4+t^2))+r*((x+t^2)^2+4*x))

def bPoly (t q r z : ℂ) :=
  let x := -(z^2)
  let k := (x+(4+t^2))^2 - 4*t^2
  r*(2*q*r-1)*k + 2*q*(x*k+t^2*((x+t^2)^2+4*x)) + 16*q*t*(x+4) + 2*r*t*(x+(4+t^2))

def cPoly (t q r z : ℂ) :=
  let x := -(z^2)
  r*(2*q*r-1)*((x+4)^2+t^2*x) + 2*q*x*((x+(4+t^2))^2-4*t^2)

def wPoly (t q r z : ℂ) :=
  let x := -(z^2)
  8*q*(x+4)+r*(x+(4+t^2))

private theorem lifted (m t q r x : ℝ) (s u : Finset Site) {n : ℕ} (a b : Fin n → Site)
    (ha : ∀ i, a i ∉ s) (h1 : Function.Injective a) (hc : Fintype.card Site - s.card = n)
    (hb : ∀ i, b i ∉ u) (h2 : Function.Injective b) (hd : Fintype.card Site - u.card = n) :
    minor (crossing (coupling m t q r) x) s u ^ 2 =
      laplace (fun i j => slot m t q r (shift x) (a i) (b j)) ^ 2 := by
  rw [square_reindex _ s u (indexing s a ha h1 hc) (indexing u b hb h2 hd),laplace_eq_det]
  congr 2
  ext i j
  exact (slot_value m t q r x (a i) (b j)).symm

theorem shift_negative {x : ℝ} (hx : 0 < x) : -(shift x ^ 2) = (x : ℂ) := by
  rw [shift, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hx.le, neg_one_mul, neg_neg]

set_option maxHeartbeats 600000

def wRows : Fin 11 → Site :=
  ![.inl 4, .inr 4, .inl 5, .inr 5, .inl 6, .inl 1, .inr 1, .inl 2, .inl 3, .inr 2, .inr 0]
def wCols : Fin 11 → Site :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5]

private theorem wBlock1 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 4, .inr 4, .inl 5, .inr 5, .inl 6, .inl 1, .inr 1, .inl 2, .inl 3, .inr 2, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5] =
      ((-(-t))*(((2)*(((-t)*(((2)*(listed (slot m t q r z) [.inl 6, .inl 1, .inr 1, .inl 2, .inl 3, .inr 2, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]) +
      0)) + 0)) + 0)) + 0) := by rfl

private theorem wBlock2 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 6, .inl 1, .inr 1, .inl 2, .inl 3, .inr 2, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2] =
      ((-(t))*(((-(z))*(((-(2))*(((q)*(listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 3, .inr 2]) +
      ((-(-t))*(listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 3, .inr 0]) +
      0))) + 0)) + ((1/4)*(((-(r))*(((-(z))*(listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 3, .inr 2]) +
      ((-(-t))*(listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 2, .inl 3]) +
      0))) + ((2)*(((-(-t))*(listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 1, .inl 3]) +
      0)) + 0))) + 0))) + 0) := by rfl

private theorem wBlock3 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 3, .inr 2] =
      ((-(z))*(((-(z))*(((m)*(1) + 0)) + 0)) + ((2)*(((-(2))*(((m)*(1) + 0)) +
      0)) + 0)) := by rfl

private theorem wBlock4 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 3, .inr 0] =
      ((-(z))*(0) + 0) := by rfl

private theorem wBlock5 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 2, .inl 3] =
      ((z)*(((-(-t))*(((m)*(1) + 0)) + 0)) + 0) := by rfl

private theorem wBlock6 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 3, .inr 2, .inr 0] [.inl 0, .inl 1, .inl 3] =
      ((z)*(0) + 0) := by rfl

set_option maxHeartbeats 2400000 in
private theorem wValue (m t q r z : ℂ) :
    laplace (fun i j => slot m t q r z (wRows i) (wCols j)) =
      -m*t^3*z*wPoly t q r z := by
  rw [via_lists]
  rw [show List.ofFn wRows = [.inl 4, .inr 4, .inl 5, .inr 5, .inl 6, .inl 1, .inr 1, .inl 2, .inl 3, .inr 2, .inr 0] by decide,
    show List.ofFn wCols = [.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5] by decide]
  simp only [wBlock1, wBlock2, wBlock3, wBlock4, wBlock5, wBlock6]
  unfold wPoly
  ring

set_option maxHeartbeats 2400000 in
theorem w_square (m t q r : ℝ) {x : ℝ} (hx : 0 < x) :
    minor (crossing (coupling m t q r) x) (E ∪ J) (I ∪ J) ^ 2 =
      ((m:ℂ)*t^3*(shift x)*(RingZeros.W t q r x 1 : ℂ)) ^ 2 := by
  rw [lifted m t q r x _ _ wRows wCols
    (by decide) (by unfold Function.Injective; decide) (by decide)
    (by decide) (by unfold Function.Injective; decide) (by decide), wValue]
  unfold wPoly RingZeros.W
  rw [shift_negative hx]
  push_cast
  ring

def cRows : Fin 11 → Site :=
  ![.inr 3, .inl 3, .inr 2, .inl 2, .inl 1, .inr 1, .inl 6, .inr 5, .inr 4, .inl 5, .inr 0]
def cCols : Fin 11 → Site :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5]

private theorem cBlock1 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 3, .inl 3, .inr 2, .inl 2, .inl 1, .inr 1, .inl 6, .inr 5, .inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5] =
      ((-(-t))*(((-(2))*(((-t)*(((q)*(listed (slot m t q r z) [.inl 1, .inr 1, .inl 6, .inr 5, .inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 1, .inr 4, .inr 5]) +
      ((-(2))*(listed (slot m t q r z) [.inl 1, .inr 1, .inl 6, .inr 5, .inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 0, .inr 4, .inr 5]) +
      0))) + 0)) + 0)) + 0) := by rfl

private theorem cBlock2 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 1, .inr 1, .inl 6, .inr 5, .inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 1, .inr 4, .inr 5] =
      ((-(z))*(((t)*(((t)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 4, .inr 5]) +
      ((-(z))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4]) +
      0))) + ((2)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 1, .inr 4]) +
      0)) + 0))) + ((-(z))*(((z)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 4, .inr 5]) +
      ((-(z))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4]) +
      0))) + ((2)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 6, .inr 4]) +
      ((2)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4]) +
      0))) + 0))) + 0))) + ((r)*(((-(r))*(((z)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 4, .inr 5]) +
      ((-(z))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4]) +
      0))) + ((2)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 6, .inr 4]) +
      ((2)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4]) +
      0))) + 0))) + ((-(t))*(((2)*(((-t)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inr 4]) +
      0)) + 0)) + 0))) + 0)) := by rfl

private theorem cBlock3 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 1, .inr 1, .inl 6, .inr 5, .inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 0, .inr 4, .inr 5] =
      ((-(z))*(((t)*(((2)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 0, .inr 4]) +
      0)) + 0)) + 0)) + ((1/4)*(((-(r))*(((z)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 4, .inr 5]) +
      ((-(z))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4]) +
      0))) + ((2)*(((-(-t))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 6, .inr 4]) +
      ((2)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4]) +
      0))) + 0))) + ((-(t))*(((2)*(((-t)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inr 4]) +
      0)) + 0)) + 0))) + 0)) := by rfl

private theorem cBlock4 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 4, .inr 5] =
      ((-(z))*(((-(-t))*(((m)*(1) + 0)) + 0)) + 0) := by rfl

private theorem cBlock5 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 5, .inr 4] =
      ((-(2))*(((-(2))*(((m)*(1) + 0)) + 0)) + ((z)*(((-(z))*(((m)*(1) + 0)) +
      0)) + 0)) := by rfl

private theorem cBlock6 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 1, .inr 4] =
      ((z)*(0) + 0) := by rfl

private theorem cBlock7 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 6, .inr 4] =
      ((z)*(0) + 0) := by rfl

private theorem cBlock8 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inl 1, .inr 4] =
      ((z)*(0) + 0) := by rfl

private theorem cBlock9 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 0] [.inl 0, .inr 0, .inr 4] =
      ((z)*(0) + 0) := by rfl

set_option maxHeartbeats 2400000 in
private theorem cValue (m t q r z : ℂ) :
    laplace (fun i j => slot m t q r z (cRows i) (cCols j)) =
      -m*t^2*cPoly t q r z := by
  rw [via_lists]
  rw [show List.ofFn cRows = [.inr 3, .inl 3, .inr 2, .inl 2, .inl 1, .inr 1, .inl 6, .inr 5, .inr 4, .inl 5, .inr 0] by decide,
    show List.ofFn cCols = [.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5] by decide]
  simp only [cBlock1, cBlock2, cBlock3, cBlock4, cBlock5, cBlock6, cBlock7, cBlock8, cBlock9]
  unfold cPoly
  ring

set_option maxHeartbeats 2400000 in
theorem c_square (m t q r : ℝ) {x : ℝ} (hx : 0 < x) :
    minor (crossing (coupling m t q r) x) (E ∪ I) (I ∪ J) ^ 2 =
      ((m:ℂ)*t^2*(RingZeros.C t q r x 1 : ℂ)) ^ 2 := by
  rw [lifted m t q r x _ _ cRows cCols
    (by decide) (by unfold Function.Injective; decide) (by decide)
    (by decide) (by unfold Function.Injective; decide) (by decide), cValue]
  unfold cPoly RingZeros.C RingZeros.L RingZeros.K
  rw [shift_negative hx]
  push_cast
  ring

def bRows : Fin 12 → Site :=
  ![.inl 3, .inr 3, .inl 4, .inr 2, .inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0]
def bCols : Fin 12 → Site :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5]

private theorem bBlock1 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 3, .inr 3, .inl 4, .inr 2, .inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5] =
      ((-(z))*(((-(2))*(((-t)*(((-t)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 5]) +
      ((-(z))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5]) +
      0))) + 0)) + 0)) + ((-(2))*(((-(-t))*(((-(z))*(((-t)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 0, .inr 1, .inr 4, .inr 5]) +
      0)) + ((-t)*(((-t)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5]) +
      0)) + 0))) + ((2)*(((-t)*(((-t)*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5]) +
      ((-(2))*(listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5]) +
      0))) + 0)) + 0))) + 0)) := by rfl

private theorem bBlock2 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 5] =
      ((2)*(((-t)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 2]) +
      0)) + 0)) + 0)) + 0) := by rfl

private theorem bBlock3 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5] =
      ((-(2))*(((-t)*(((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inr 0]) +
      0)) + 0)) + 0)) + 0) := by rfl

private theorem bBlock4 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inl 6, .inr 0, .inr 1, .inr 4, .inr 5] =
      ((2)*(((-(2))*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 5]) +
      ((2)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      0))) + ((-(z))*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + 0))) + ((-t)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 4]) +
      0)) + 0)) + 0))) + ((z)*(((z)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 5]) +
      ((2)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      0))) + ((-(z))*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + 0))) + ((-t)*(((-t)*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + ((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inr 0]) +
      0)) + 0))) + 0))) + 0)) := by rfl

private theorem bBlock5 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5] =
      ((-t)*(((z)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 5]) +
      ((2)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      0))) + ((-(z))*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + 0))) + ((-t)*(((-t)*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + ((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inr 0]) +
      0)) + 0))) + 0))) + ((-(2))*(((-t)*(((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 4, .inr 0]) +
      0)) + 0)) + 0)) + 0)) := by rfl

private theorem bBlock6 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5] =
      ((-(2))*(((-t)*(((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 3, .inr 0]) +
      0)) + 0)) + 0)) + 0) := by rfl

private theorem bBlock7 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 2] =
      ((q)*(((-(r))*(0) + 0)) + ((-(-t))*(((-(r))*(((-(1/4))*(((m)*(1) + 0)) +
      0)) + 0)) + 0)) := by rfl

private theorem bBlock8 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inr 0] =
      ((z)*(((-(r))*(((-(1/4))*(((m)*(1) + 0)) + 0)) + 0)) + ((-(q))*(((-(r))*(0) +
      ((2)*(((-(z))*(((m)*(1) + 0)) + 0)) + 0))) + 0)) := by rfl

private theorem bBlock9 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 5] =
      ((q)*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem bBlock10 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1] =
      ((q)*(((-(r))*(((-(r))*(((m)*(1) + 0)) + 0)) + ((z)*(((-(z))*(((m)*(1) +
      0)) + 0)) + 0))) + ((-(2))*(((-(r))*(((-(1/4))*(((m)*(1) + 0)) + 0)) + 0)) +
      0)) := by rfl

private theorem bBlock11 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0] =
      ((-(q))*(((-(r))*(0) + ((t)*(((-(z))*(((m)*(1) + 0)) + 0)) + 0))) + 0) := by rfl

private theorem bBlock12 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 4] =
      ((q)*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem bBlock13 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inr 0] =
      ((-(q))*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem bBlock14 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 4, .inr 0] =
      ((-(q))*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem bBlock15 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 3, .inr 0] =
      ((-(q))*(((-(r))*(0) + 0)) + 0) := by rfl

set_option maxHeartbeats 2400000 in
private theorem bValue (m t q r z : ℂ) :
    laplace (fun i j => slot m t q r z (bRows i) (bCols j)) =
      m*t^2*z*bPoly t q r z := by
  rw [via_lists]
  rw [show List.ofFn bRows = [.inl 3, .inr 3, .inl 4, .inr 2, .inr 4, .inl 5, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] by decide,
    show List.ofFn bCols = [.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 4, .inr 5] by decide]
  simp only [bBlock1, bBlock2, bBlock3, bBlock4, bBlock5, bBlock6, bBlock7, bBlock8, bBlock9, bBlock10, bBlock11, bBlock12, bBlock13, bBlock14, bBlock15]
  unfold bPoly
  ring

set_option maxHeartbeats 2400000 in
theorem b_square (m t q r : ℝ) {x : ℝ} (hx : 0 < x) :
    minor (crossing (coupling m t q r) x) E J ^ 2 =
      ((m:ℂ)*t^2*(shift x)*(RingZeros.B t q r x 1 : ℂ)) ^ 2 := by
  rw [lifted m t q r x _ _ bRows bCols
    (by decide) (by unfold Function.Injective; decide) (by decide)
    (by decide) (by unfold Function.Injective; decide) (by decide), bValue]
  unfold bPoly RingZeros.B RingZeros.P RingZeros.K
  rw [shift_negative hx]
  push_cast
  ring

def uRows : Fin 12 → Site :=
  ![.inl 4, .inr 3, .inr 4, .inl 3, .inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0]
def uCols : Fin 12 → Site :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]

private theorem uBlock1 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 4, .inr 3, .inr 4, .inl 3, .inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5] =
      ((-(2))*(((-(-t))*(((-(2))*(((2)*(listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 6, .inr 0, .inr 1, .inr 4, .inr 5]) +
      0)) + ((z)*(((-(2))*(listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5]) +
      0)) + 0))) + 0)) + ((-t)*(((-(-t))*(((-(2))*(((2)*(listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 6, .inr 0, .inr 1, .inr 3, .inr 5]) +
      ((-(-t))*(listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 6, .inr 0, .inr 1, .inr 2, .inr 5]) +
      0))) + 0)) + ((-(z))*(((2)*(((-(z))*(listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 6, .inr 0, .inr 1, .inr 2, .inr 5]) +
      ((-(2))*(listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inl 6, .inr 0, .inr 1, .inr 5]) +
      0))) + 0)) + 0))) + 0)) := by rfl

private theorem uBlock2 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 6, .inr 0, .inr 1, .inr 4, .inr 5] =
      ((2)*(((-t)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 5]) +
      ((2)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      0))) + ((-(z))*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + 0))) + 0)) + ((-(-t))*(((-t)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 4]) +
      0)) + 0)) + 0)) + 0)) := by rfl

private theorem uBlock3 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 5, .inl 6, .inr 0, .inr 1, .inr 5] =
      ((-(z))*(((-t)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 5]) +
      ((2)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      0))) + ((-(z))*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + 0))) + 0)) + ((-(-t))*(((-t)*(((-t)*(((z)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1]) +
      ((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0]) +
      0))) + ((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inr 0]) +
      0)) + 0))) + 0)) + 0)) := by rfl

private theorem uBlock4 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 6, .inr 0, .inr 1, .inr 3, .inr 5] =
      ((-(-t))*(((-t)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 3]) +
      0)) + 0)) + 0)) + 0) := by rfl

private theorem uBlock5 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 6, .inr 0, .inr 1, .inr 2, .inr 5] =
      ((-(-t))*(((-t)*(((2)*(((-(t))*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 2]) +
      0)) + 0)) + ((z)*(((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inr 0]) +
      0)) + 0)) + 0))) + 0) := by rfl

private theorem uBlock6 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inl 3, .inl 6, .inr 0, .inr 1, .inr 5] =
      ((-(-t))*(((-t)*(((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 3, .inr 0]) +
      0)) + 0)) + ((-(2))*(((-(2))*(((t)*(listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inr 0]) +
      0)) + 0)) + 0))) + 0) := by rfl

private theorem uBlock7 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 5] =
      ((q)*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem uBlock8 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 1] =
      ((q)*(((-(r))*(((-(r))*(((m)*(1) + 0)) + 0)) + ((z)*(((-(z))*(((m)*(1) +
      0)) + 0)) + 0))) + ((-(2))*(((-(r))*(((-(1/4))*(((m)*(1) + 0)) + 0)) + 0)) +
      0)) := by rfl

private theorem uBlock9 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 6, .inr 0] =
      ((-(q))*(((-(r))*(0) + ((t)*(((-(z))*(((m)*(1) + 0)) + 0)) + 0))) + 0) := by rfl

private theorem uBlock10 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 4] =
      ((q)*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem uBlock11 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 5, .inr 0] =
      ((-(q))*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem uBlock12 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 3] =
      ((q)*(((-(r))*(0) + 0)) + 0) := by rfl

private theorem uBlock13 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inr 0, .inr 2] =
      ((q)*(((-(r))*(0) + 0)) + ((-(-t))*(((-(r))*(((-(1/4))*(((m)*(1) + 0)) +
      0)) + 0)) + 0)) := by rfl

private theorem uBlock14 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 2, .inr 0] =
      ((z)*(((-(r))*(((-(1/4))*(((m)*(1) + 0)) + 0)) + 0)) + ((-(q))*(((-(r))*(0) +
      ((2)*(((-(z))*(((m)*(1) + 0)) + 0)) + 0))) + 0)) := by rfl

private theorem uBlock15 (m t q r z : ℂ) :
    listed (slot m t q r z) [.inl 2, .inr 1, .inl 1, .inr 0] [.inl 0, .inl 1, .inl 3, .inr 0] =
      ((-(q))*(((-(r))*(0) + 0)) + 0) := by rfl

set_option maxHeartbeats 2400000 in
private theorem uValue (m t q r z : ℂ) :
    laplace (fun i j => slot m t q r z (uRows i) (uCols j)) =
      -m*t^2*uPoly t q r z := by
  rw [via_lists]
  rw [show List.ofFn uRows = [.inl 4, .inr 3, .inr 4, .inl 3, .inl 5, .inr 2, .inr 5, .inl 6, .inl 2, .inr 1, .inl 1, .inr 0] by decide,
    show List.ofFn uCols = [.inl 0, .inl 1, .inl 2, .inl 3, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5] by decide]
  simp only [uBlock1, uBlock2, uBlock3, uBlock4, uBlock5, uBlock6, uBlock7, uBlock8, uBlock9, uBlock10, uBlock11, uBlock12, uBlock13, uBlock14, uBlock15]
  unfold uPoly
  ring

set_option maxHeartbeats 2400000 in
theorem u_square (m t q r : ℝ) {x : ℝ} (hx : 0 < x) :
    minor (crossing (coupling m t q r) x) E I ^ 2 =
      ((m:ℂ)*t^2*(RingZeros.U t q r x 1 : ℂ)) ^ 2 := by
  rw [lifted m t q r x _ _ uRows uCols
    (by decide) (by unfold Function.Injective; decide) (by decide)
    (by decide) (by unfold Function.Injective; decide) (by decide), uValue]
  unfold uPoly RingZeros.U RingZeros.C RingZeros.L RingZeros.P RingZeros.K
  rw [shift_negative hx]
  push_cast
  ring

end
end GHUX.RingMatrix
