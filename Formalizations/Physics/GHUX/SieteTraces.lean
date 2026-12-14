/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteStatement
public import Formalizations.Physics.GHUX.SpectralCoefficients
public import Formalizations.Physics.GHUX.SpectralNewton

/-!
# Bridge of the traces (GHU X, T9, gap H2, traces part)

The traces `tr(U^k)`, `k ≤ 9`, of the unit matrix `U = p.unitMatrix` as functions of the real
coefficients `c_k = raw p.A p.center k` of its characteristic polynomial, by the Newton identities
of `SpectralNewton.newton` and `SpectralCoefficients.raw_coeff`. Then `traceSum p k = f^k · P_k(c)`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open Finset
noncomputable section

/-- Coefficient `c_k` of the characteristic polynomial of the unit matrix (`raw`). -/
def cc (p : Parameters) (k : ℕ) : ℝ := raw p.A p.center k

/-- Newton step for the unit matrix (`n+1 ≤ 13`). -/
theorem newton_step (p : Parameters) (n : ℕ) (hn : n + 1 ≤ 13) :
    (p.unitMatrix ^ (n + 1)).trace =
      -(∑ i ∈ range n, (p.unitMatrix ^ (i + 1)).trace * (p.cc (n - i) : ℂ)) -
        ((n : ℂ) + 1) * (p.cc (n + 1) : ℂ) := by
  have h := GHUX.Spectral.newton p.unitMatrix n
  rw [raw_coeff p hn] at h
  have h2 : (∑ i ∈ range n, (p.unitMatrix ^ (i + 1)).trace *
      p.unitMatrix.charpolyRev.coeff (n - i)) =
      ∑ i ∈ range n, (p.unitMatrix ^ (i + 1)).trace * (p.cc (n - i) : ℂ) := by
    apply sum_congr rfl
    intro i hi
    rw [raw_coeff p (by have := mem_range.mp hi; omega)]
    rfl
  rw [h2] at h
  have e : (raw p.A p.center (n + 1) : ℂ) = (p.cc (n + 1) : ℂ) := rfl
  rw [e] at h
  linear_combination h

/-- Newton power sums from the coefficients. -/
def P1 (c : ℕ → ℝ) : ℝ := -c 1
def P2 (c : ℕ → ℝ) : ℝ := -(P1 c * c 1) - 2 * c 2
def P3 (c : ℕ → ℝ) : ℝ := -(P1 c * c 2 + P2 c * c 1) - 3 * c 3
def P4 (c : ℕ → ℝ) : ℝ := -(P1 c * c 3 + P2 c * c 2 + P3 c * c 1) - 4 * c 4
def P5 (c : ℕ → ℝ) : ℝ := -(P1 c * c 4 + P2 c * c 3 + P3 c * c 2 + P4 c * c 1) - 5 * c 5
def P6 (c : ℕ → ℝ) : ℝ :=
  -(P1 c * c 5 + P2 c * c 4 + P3 c * c 3 + P4 c * c 2 + P5 c * c 1) - 6 * c 6
def P7 (c : ℕ → ℝ) : ℝ :=
  -(P1 c * c 6 + P2 c * c 5 + P3 c * c 4 + P4 c * c 3 + P5 c * c 2 + P6 c * c 1) - 7 * c 7
def P8 (c : ℕ → ℝ) : ℝ :=
  -(P1 c * c 7 + P2 c * c 6 + P3 c * c 5 + P4 c * c 4 + P5 c * c 3 + P6 c * c 2 +
    P7 c * c 1) - 8 * c 8
def P9 (c : ℕ → ℝ) : ℝ :=
  -(P1 c * c 8 + P2 c * c 7 + P3 c * c 6 + P4 c * c 5 + P5 c * c 4 + P6 c * c 3 +
    P7 c * c 2 + P8 c * c 1) - 9 * c 9

theorem tr1 (p : Parameters) : (p.unitMatrix ^ 1).trace = (P1 p.cc : ℂ) := by
  have h := newton_step p 0 (by norm_num)
  
  norm_num only [sum_range_succ, sum_range_zero] at h
  
  rw [h]; simp only [P1]; push_cast; ring

theorem tr2 (p : Parameters) : (p.unitMatrix ^ 2).trace = (P2 p.cc : ℂ) := by
  have h := newton_step p 1 (by norm_num)
  have h1 := tr1 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; 
  rw [h]; simp only [P2, P1]; push_cast; ring

theorem tr3 (p : Parameters) : (p.unitMatrix ^ 3).trace = (P3 p.cc : ℂ) := by
  have h := newton_step p 2 (by norm_num)
  have h1 := tr1 p; have h2 := tr2 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; rw [h2] at h; 
  rw [h]; simp only [P3, P1, P2]; push_cast; ring

theorem tr4 (p : Parameters) : (p.unitMatrix ^ 4).trace = (P4 p.cc : ℂ) := by
  have h := newton_step p 3 (by norm_num)
  have h1 := tr1 p; have h2 := tr2 p; have h3 := tr3 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; rw [h2] at h; rw [h3] at h; 
  rw [h]; simp only [P4, P1, P2, P3]; push_cast; ring

theorem tr5 (p : Parameters) : (p.unitMatrix ^ 5).trace = (P5 p.cc : ℂ) := by
  have h := newton_step p 4 (by norm_num)
  have h1 := tr1 p; have h2 := tr2 p; have h3 := tr3 p; have h4 := tr4 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; rw [h2] at h; rw [h3] at h; rw [h4] at h; 
  rw [h]; simp only [P5, P1, P2, P3, P4]; push_cast; ring

theorem tr6 (p : Parameters) : (p.unitMatrix ^ 6).trace = (P6 p.cc : ℂ) := by
  have h := newton_step p 5 (by norm_num)
  have h1 := tr1 p; have h2 := tr2 p; have h3 := tr3 p; have h4 := tr4 p; have h5 := tr5 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; rw [h2] at h; rw [h3] at h; rw [h4] at h; rw [h5] at h; 
  rw [h]; simp only [P6, P1, P2, P3, P4, P5]; push_cast; ring

theorem tr7 (p : Parameters) : (p.unitMatrix ^ 7).trace = (P7 p.cc : ℂ) := by
  have h := newton_step p 6 (by norm_num)
  have h1 := tr1 p; have h2 := tr2 p; have h3 := tr3 p; have h4 := tr4 p; have h5 := tr5 p; have h6 := tr6 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; rw [h2] at h; rw [h3] at h; rw [h4] at h; rw [h5] at h; rw [h6] at h; 
  rw [h]; simp only [P7, P1, P2, P3, P4, P5, P6]; push_cast; ring

theorem tr8 (p : Parameters) : (p.unitMatrix ^ 8).trace = (P8 p.cc : ℂ) := by
  have h := newton_step p 7 (by norm_num)
  have h1 := tr1 p; have h2 := tr2 p; have h3 := tr3 p; have h4 := tr4 p; have h5 := tr5 p; have h6 := tr6 p; have h7 := tr7 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; rw [h2] at h; rw [h3] at h; rw [h4] at h; rw [h5] at h; rw [h6] at h; rw [h7] at h; 
  rw [h]; simp only [P8, P1, P2, P3, P4, P5, P6, P7]; push_cast; ring

theorem tr9 (p : Parameters) : (p.unitMatrix ^ 9).trace = (P9 p.cc : ℂ) := by
  have h := newton_step p 8 (by norm_num)
  have h1 := tr1 p; have h2 := tr2 p; have h3 := tr3 p; have h4 := tr4 p; have h5 := tr5 p; have h6 := tr6 p; have h7 := tr7 p; have h8 := tr8 p;
  norm_num only [sum_range_succ, sum_range_zero] at h
  rw [h1] at h; rw [h2] at h; rw [h3] at h; rw [h4] at h; rw [h5] at h; rw [h6] at h; rw [h7] at h; rw [h8] at h; 
  rw [h]; simp only [P9, P1, P2, P3, P4, P5, P6, P7, P8]; push_cast; ring

end
end Parameters
end GHUX.Spectral
