/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PlaneLifts

/-!
# Change of order and phase of the singular values

Permutations and phase of the third axis by explicit unitary matrices. These lemmas are used for
the order of the rotations and for the construction with a repeated slope, where the eigenspace of
dimension two is preserved.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {r s t : ℝ} {a b c u v w : ℂ}

def cycle : M3 := !![0,1,0; 0,0,1; 1,0,0]
def swap : M3 := !![1,0,0; 0,0,1; 0,1,0]

private theorem cycle_iso : cycleᴴ * cycle = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem swap_iso : swapᴴ * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap,Matrix.mul_apply,Fin.sum_univ_succ]

namespace Form

theorem reorder {M : M3} (h : Form s t r M) : Form r s t M := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  have hc : cycle * origin r s t * cycleᴴ = origin s t r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycle,origin,tri,Matrix.mul_apply,Fin.sum_univ_succ]
  refine ⟨P*cycle,cycleᴴ*Q,orth_comp hp cycle_iso,
    orth_comp (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp cycle_iso) hq,?_⟩
  rw [← he,← hc]
  simp only [Matrix.mul_assoc]

theorem permute {M : M3} (h : Form r t s M) : Form r s t M := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  have hc : swap * origin r s t * swap = origin r t s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swap,origin,tri,Matrix.mul_apply,Fin.sum_univ_succ]
  refine ⟨P*swap,swap*Q,orth_comp hp swap_iso,orth_comp swap_iso hq,?_⟩
  rw [← he,← hc]
  simp only [Matrix.mul_assoc]

theorem phase {d : ℝ} (h : Form r s t (tri a b d u 0 0))
    (hd : 0 < d) (hc : ‖c‖^2 = d^2) :
    Form r s t (tri a b c u 0 0) := by
  have hn : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hu : c / d * conj (c / d) = 1 := by
    rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,← square_abs,hc,
      Complex.ofReal_pow,sq,div_self (mul_ne_zero hn hn)]
  rw [map_div₀,Complex.conj_ofReal] at hu
  let M := tri 1 1 (c/d) 0 0 0
  have hp : Mᴴ * M = 1 := by
    apply mul_eq_one_comm.mp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,tri,Matrix.mul_apply,Fin.sum_univ_succ,hu]
  have he : M * tri a b d u 0 0 * 1 = tri a b c u 0 0 := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,tri,Matrix.mul_apply,Fin.sum_univ_succ,hn]
  rw [← he]
  exact h.transform hp (by simp)

end Form
end GHUX.Boundary
