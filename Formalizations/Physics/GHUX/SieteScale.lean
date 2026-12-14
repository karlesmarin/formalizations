/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteSmooth

/-!
# Homogeneity of `dataMap` in `f` (GHU X, T9, gap H4(c))

Replacing `f` by `λ f` multiplies the seven data by `λ, λ², λ⁴, λ⁹, λ², λ⁴, λ⁶`. It allows a
point of the box to be taken to `f = 1` (mean of `H` equal to one).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open GHUX.Siete
noncomputable section

/-- Change of scale of the first coordinate (`f`). -/
def scl (lam : ℝ) (y : Fin 7 → ℝ) : Fin 7 → ℝ := Function.update y 0 (lam * y 0)

theorem cc_scl (lam : ℝ) (y : Fin 7 → ℝ) (k : ℕ) : (ofVec (scl lam y)).cc k = (ofVec y).cc k := by
  simp [cc, raw, center, A, h, D, F, I, s, v, Q, R, N, P, ofVec, scl, Function.update]

theorem dm0 (y : Fin 7 → ℝ) : dataMap y 0 = (ofVec y).traceSum 1 := rfl
theorem dm1 (y : Fin 7 → ℝ) : dataMap y 1 = (ofVec y).traceSum 2 := rfl
theorem dm2 (y : Fin 7 → ℝ) : dataMap y 2 = (ofVec y).traceSum 4 := rfl
theorem dm3 (y : Fin 7 → ℝ) : dataMap y 3 = (ofVec y).traceSum 9 := rfl
theorem dm4 (y : Fin 7 → ℝ) : dataMap y 4 = (ofVec y).activeMoment 1 := rfl
theorem dm5 (y : Fin 7 → ℝ) : dataMap y 5 = (ofVec y).activeMoment 2 := rfl
theorem dm6 (y : Fin 7 → ℝ) : dataMap y 6 = (ofVec y).activeMoment 3 := rfl

theorem dataMap_scl (lam : ℝ) (y : Fin 7 → ℝ) :
    dataMap (scl lam y) 0 = lam * dataMap y 0 ∧ dataMap (scl lam y) 1 = lam ^ 2 * dataMap y 1 ∧
    dataMap (scl lam y) 2 = lam ^ 4 * dataMap y 2 ∧ dataMap (scl lam y) 3 = lam ^ 9 * dataMap y 3 ∧
    dataMap (scl lam y) 4 = lam ^ 2 * dataMap y 4 ∧ dataMap (scl lam y) 5 = lam ^ 4 * dataMap y 5 ∧
    dataMap (scl lam y) 6 = lam ^ 6 * dataMap y 6 := by
  have hf : (ofVec (scl lam y)).f = lam * (ofVec y).f := by simp [ofVec, scl]
  have e2 : (ofVec (scl lam y)).cc = (ofVec y).cc := funext (fun k => cc_scl lam y k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dm0, dm0, traceSum_P _ 1 (tr1 _), traceSum_P _ 1 (tr1 _), hf, e2]; ring
  · rw [dm1, dm1, traceSum_P _ 2 (tr2 _), traceSum_P _ 2 (tr2 _), hf, e2]; ring
  · rw [dm2, dm2, traceSum_P _ 4 (tr4 _), traceSum_P _ 4 (tr4 _), hf, e2]; ring
  · rw [dm3, dm3, traceSum_P _ 9 (tr9 _), traceSum_P _ 9 (tr9 _), hf, e2]; ring
  · rw [dm4, dm4, moment1, moment1]
    simp [Nn, Hn, ofVec, scl, Function.update]; ring
  · rw [dm5, dm5, moment2, moment2]
    simp [Nn, An, Zn, Qn, Hn, ofVec, scl, Function.update]; ring
  · rw [dm6, dm6, moment3, moment3]
    simp [Nn, An, Zn, Qn, Rn, Ln, un, ln, Hn, ofVec, scl, Function.update]; ring

end
end Parameters
end GHUX.Spectral
