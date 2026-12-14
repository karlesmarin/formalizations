/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralHermitian
public import Formalizations.Physics.GHUX.SpectralOrdered

/-!
# Conservative spectrum and separation of thirteen eigenvalues

The polynomial of the matrix without insertions has the thirteen ordered roots. Weyl monotonicity
with the two nonnegative insertions preserves a uniform separation between signed eigenvalues.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Gap
open GHUX.Spectral Parameters GHUX.RingMatrix
noncomputable section

variable {p : Parameters}

def before (hp : Box p) : Fin 13 → ℝ :=
  ![sigma hp 5,sigma hp 4,sigma hp 3,sigma hp 2,sigma hp 1,sigma hp 0,0,
    -sigma hp 0,-sigma hp 1,-sigma hp 2,-sigma hp 3,-sigma hp 4,-sigma hp 5]

theorem before_step (hp : Box p) (i : Fin 12) :
    1/1000 < before hp i.castSucc - before hp i.succ := by
  fin_cases i
  · change 1/1000 < (sigma hp 5) - (sigma hp 4)
    exact sigma_gap hp 4
  · change 1/1000 < (sigma hp 4) - (sigma hp 3)
    exact sigma_gap hp 3
  · change 1/1000 < (sigma hp 3) - (sigma hp 2)
    exact sigma_gap hp 2
  · change 1/1000 < (sigma hp 2) - (sigma hp 1)
    exact sigma_gap hp 1
  · change 1/1000 < (sigma hp 1) - (sigma hp 0)
    exact sigma_gap hp 0
  · change 1/1000 < (sigma hp 0) - (0)
    linarith only [(sigma_bounds hp 0).1]
  · change 1/1000 < (0) - (-sigma hp 0)
    linarith only [(sigma_bounds hp 0).1]
  · change 1/1000 < (-sigma hp 0) - (-sigma hp 1)
    rw [neg_sub_neg]
    exact sigma_gap hp 0
  · change 1/1000 < (-sigma hp 1) - (-sigma hp 2)
    rw [neg_sub_neg]
    exact sigma_gap hp 1
  · change 1/1000 < (-sigma hp 2) - (-sigma hp 3)
    rw [neg_sub_neg]
    exact sigma_gap hp 2
  · change 1/1000 < (-sigma hp 3) - (-sigma hp 4)
    rw [neg_sub_neg]
    exact sigma_gap hp 3
  · change 1/1000 < (-sigma hp 4) - (-sigma hp 5)
    rw [neg_sub_neg]
    exact sigma_gap hp 4

theorem before_anti (hp : Box p) : StrictAnti (before hp) := by
  intro i j hij
  have H : StrictMono (fun i => -before hp i) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    linarith only [before_step hp k]
  exact neg_lt_neg_iff.mp (H hij)

theorem zero_pair (hp : Box p) (j : Fin 6) :
    p.initial.unitMatrix.charpoly.eval (sigma hp j:ℂ) = 0 ∧
    p.initial.unitMatrix.charpoly.eval ((-sigma hp j:ℝ):ℂ) = 0 := by
  rw [initial_eval,initial_eval,neg_sq,sigma_sq,vanish]
  simp

theorem ordered_initial (hp : Box p) : p.initial.levels = before hp := by
  apply Weyl.recognize p.initial.hermitian _ _ (before_anti hp)
  intro i
  fin_cases i
  · exact (zero_pair hp 5).1
  · exact (zero_pair hp 4).1
  · exact (zero_pair hp 3).1
  · exact (zero_pair hp 2).1
  · exact (zero_pair hp 1).1
  · exact (zero_pair hp 0).1
  · change p.initial.unitMatrix.charpoly.eval ((0:ℝ):ℂ) = 0
    rw [initial_eval,zero_mul,Complex.ofReal_zero]
  · exact (zero_pair hp 0).2
  · exact (zero_pair hp 1).2
  · exact (zero_pair hp 2).2
  · exact (zero_pair hp 3).2
  · exact (zero_pair hp 4).2
  · exact (zero_pair hp 5).2

theorem band (hp : Box p) (j : Fin 13) :
    before hp j ≤ p.levels j ∧ p.levels j ≤ before hp j + 1/5000 := by
  rw [← ordered_initial]
  exact p.shift_bound hp j

theorem signed_gap (hp : Box p) (i : Fin 12) :
    4/5000 < p.levels i.castSucc - p.levels i.succ := by
  linarith only [before_step hp i,(band hp i.castSucc).1,(band hp i.succ).2]

theorem signed_bounds (hp : Box p) (i : Fin 13) : |p.levels i| < 5 := by
  have ha := before_anti hp
  have hu : before hp i ≤ sigma hp 5 := ha.antitone (Fin.zero_le i)
  have hl : -sigma hp 5 ≤ before hp i := ha.antitone (Fin.le_last i)
  rw [abs_lt]
  constructor <;> linarith only [hu,hl,(sigma_bounds hp 5).2,(band hp i).1,(band hp i).2]

end
end GHUX.Spectral.Gap
