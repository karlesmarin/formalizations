/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopSolve

/-!
# Integer matrix of the three nominal rings

The common scale 10²⁴ eliminates denominators from the thirteen rows. The equality with the
seven-plus-six field matrix of RingBridge is proved, with the variable insertion expressed in
units of 10⁻²⁴.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

namespace Solve
open Matrix RingMatrix Propagator

def divisor : ℤ := 10^24
def firstAlpha : ℤ := 4467031249999999
def secondAlpha : ℤ := 39037355168529984
def thirdAlpha : ℤ := 223886964536690040

def rect (i : Fin 7) (j : Fin 6) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 1871957341928614600000
  | 1, 0 => 250000000000000000000000
  | 1, 1 => 400000000000000000000000
  | 2, 0 => 300000000000000000000000
  | 2, 1 => 2000000000000000000000000
  | 2, 2 => -1000000000000000000000000
  | 3, 2 => 2000000000000000000000000
  | 3, 3 => -1000000000000000000000000
  | 4, 3 => 2000000000000000000000000
  | 4, 4 => -1000000000000000000000000
  | 5, 4 => 2000000000000000000000000
  | 5, 5 => -1000000000000000000000000
  | 6, 1 => 1000000000000000000000000
  | 6, 5 => 2000000000000000000000000
  | _, _ => 0

def scaled (a : ℤ) : ZM
  | .inl i, .inl j => if i = j ∧ i = 4 then a else 0
  | .inl i, .inr j => rect i j
  | .inr j, .inl i => rect i j
  | .inr i, .inr j => if i = j ∧ i = 3 then 500000000000000000 else 0

noncomputable section

def mD : ℝ := 18719573419286146 / 10^19
def benchmark (a : ℤ) : Matrix Site Site ℂ :=
  model mD 1 (3/10) (2/5) ((a : ℂ)/10^24) (1/2000000)

set_option maxHeartbeats 2400000 in
theorem rect_eq (i : Fin 7) (j : Fin 6) :
    (rect i j : ℂ) = (divisor : ℂ) * coupling mD 1 (3/10) (2/5) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [divisor, mD, rect, coupling, bond, GHUX.Sparse.value]

theorem matrix_eq (a : ℤ) : cMat (scaled a) = (divisor : ℂ) • benchmark a := by
  ext i j : 1
  rcases i with i|i <;> rcases j with j|j
  · simp only [cMat, of_apply, scaled, Matrix.smul_apply, smul_eq_mul, benchmark, model, mass,
      fromBlocks_apply₁₁, diagonal_apply, p]
    by_cases hij : i = j
    · subst j
      by_cases he : i = 4
      · norm_num [he,divisor]
        ring
      · simp [he]
    · simp [hij]
  · exact rect_eq i j
  · exact rect_eq j i
  · simp only [cMat, of_apply, scaled, Matrix.smul_apply, smul_eq_mul, benchmark, model, mass,
      fromBlocks_apply₂₂, diagonal_apply, rsite]
    by_cases hij : i = j
    · subst j
      by_cases he : i = 3
      · norm_num [he,divisor]
      · simp [he]
    · simp [hij]

theorem from_data {a : ℤ} {B : Poly.P} {v : CV} {x : ℝ} (hx : 0 < x)
    (ok : solved divisor (scaled a) B v = true) :
    (Poly.val x (v (Sum.inl 0)) : ℂ) =
    (Poly.val x B : ℂ) * active mD 1 (3/10) (2/5) ((a : ℂ)/10^24) (1/2000000) x :=
  solved_active hx (by norm_num [divisor]) (benchmark a) (matrix_eq a) ok

end
end Solve
end GHUX.Loop
