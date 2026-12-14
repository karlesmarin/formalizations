/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteBridge

/-!
# Bridge of the active moments (GHU X, T9, gap H2, moments part)

`M_k = ((𝓜²)^k)_{νν}` with `ν = Sum.inl 0`. One computes `M₁ = N`, `M₂ = N·A`,
`M₃ = N(A² + L)` by means of the row vectors `e_νᵀ U^k`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace GHUX.Spectral
namespace Parameters
open GHUX.RingMatrix Matrix
noncomputable section

theorem U_ll (p : Parameters) (i j : Fin 7) :
    p.unitMatrix (Sum.inl i) (Sum.inl j) = if i = j then (if i = 4 then (p.a : ℂ) else 0) else 0 := by
  simp [unitMatrix, model, GHUX.Propagator.mass, GHUX.RingMatrix.p, Matrix.diagonal_apply]

theorem U_lr (p : Parameters) (i : Fin 7) (j : Fin 6) :
    p.unitMatrix (Sum.inl i) (Sum.inr j) = coupling p.m p.t p.q p.r i j := by
  simp [unitMatrix, model, GHUX.Propagator.mass]

theorem U_rl (p : Parameters) (i : Fin 7) (j : Fin 6) :
    p.unitMatrix (Sum.inr j) (Sum.inl i) = coupling p.m p.t p.q p.r i j := by
  simp [unitMatrix, model, GHUX.Propagator.mass]

theorem U_rr (p : Parameters) (i j : Fin 6) :
    p.unitMatrix (Sum.inr i) (Sum.inr j) = if i = j then (if i = 3 then (p.b : ℂ) else 0) else 0 := by
  simp [unitMatrix, model, GHUX.Propagator.mass, GHUX.RingMatrix.rsite, Matrix.diagonal_apply]

theorem U_symm (p : Parameters) : p.unitMatrix.transpose = p.unitMatrix := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [transpose_apply, U_ll]; by_cases h : i = j <;> simp [h, eq_comm]
  · simp only [transpose_apply, U_rl, U_lr]
  · simp only [transpose_apply, U_rl, U_lr]
  · simp only [transpose_apply, U_rr]; by_cases h : i = j <;> simp [h, eq_comm]

theorem sq_diag (p : Parameters) (k : ℕ) :
    (p.unitMatrix ^ (2 * k)) (Sum.inl 0) (Sum.inl 0) =
      ∑ j, ((p.unitMatrix ^ k) (Sum.inl 0) j) ^ 2 := by
  have hs : (p.unitMatrix ^ k).transpose = p.unitMatrix ^ k := by
    rw [transpose_pow, U_symm]
  rw [two_mul, pow_add, mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have := congrFun (congrFun hs (Sum.inl 0)) j
  simp only [transpose_apply] at this
  rw [← this]; ring

theorem M1_unit (p : Parameters) :
    (p.unitMatrix ^ 2) (Sum.inl 0) (Sum.inl 0) = ((p.m ^ 2 : ℝ) : ℂ) := by
  simp [pow_two, mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_six, U_ll, U_lr, U_rl, coupling, bond, GHUX.Sparse.value, Option.getD]

theorem row2l (p : Parameters) (i : Fin 7) :
    (p.unitMatrix ^ 2) (Sum.inl 0) (Sum.inl i) =
      ![(p.m : ℂ) ^ 2, (p.m : ℂ) / 4, (p.m : ℂ) * p.q, 0, 0, 0, 0] i := by
  fin_cases i <;> simp [pow_two, mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_six, U_ll, U_lr, U_rl, coupling, bond, GHUX.Sparse.value, Option.getD] <;> ring

theorem row2r (p : Parameters) (j : Fin 6) :
    (p.unitMatrix ^ 2) (Sum.inl 0) (Sum.inr j) = 0 := by
  fin_cases j <;> simp [pow_two, mul_apply, Fintype.sum_sum_type,
    U_ll, U_lr, U_rr, coupling, bond, GHUX.Sparse.value, Option.getD]

theorem M2_unit (p : Parameters) :
    (p.unitMatrix ^ 4) (Sum.inl 0) (Sum.inl 0) =
      ((p.m ^ 2 * (p.m ^ 2 + 1 / 16 + p.q ^ 2) : ℝ) : ℂ) := by
  have := sq_diag p 2
  rw [show 2 * 2 = 4 from rfl] at this
  rw [this]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_seven, Fin.sum_univ_six, row2l, row2r]
  simp
  push_cast; ring

theorem row3l (p : Parameters) (i : Fin 7) :
    (p.unitMatrix ^ 3) (Sum.inl 0) (Sum.inl i) = 0 := by
  have h : p.unitMatrix ^ 3 = p.unitMatrix ^ 2 * p.unitMatrix := by rw [pow_succ]
  rw [h, mul_apply]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_seven, Fin.sum_univ_six, row2l, row2r]
  fin_cases i <;> simp [U_ll, U_rl]

theorem row3r (p : Parameters) (j : Fin 6) :
    (p.unitMatrix ^ 3) (Sum.inl 0) (Sum.inr j) =
      ![(p.m : ℂ) * ((p.m : ℂ) ^ 2 + 1 / 16 + (p.q : ℂ) ^ 2),
        (p.m : ℂ) * ((p.r : ℂ) / 4 + 2 * p.q), -((p.m : ℂ) * p.q * p.t), 0, 0, 0] j := by
  have h : p.unitMatrix ^ 3 = p.unitMatrix ^ 2 * p.unitMatrix := by rw [pow_succ]
  rw [h, mul_apply]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_seven, Fin.sum_univ_six, row2l, row2r]
  fin_cases j <;> simp [U_lr, coupling, bond, GHUX.Sparse.value, Option.getD] <;> ring

theorem M3_unit (p : Parameters) :
    (p.unitMatrix ^ 6) (Sum.inl 0) (Sum.inl 0) =
      ((p.m ^ 2 * ((p.m ^ 2 + 1 / 16 + p.q ^ 2) ^ 2 + (p.r ^ 2 / 16 + (4 + p.t ^ 2) * p.q ^ 2 +
        p.q * p.r)) : ℝ) : ℂ) := by
  have := sq_diag p 3
  rw [show 2 * 3 = 6 from rfl] at this
  rw [this]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_seven, Fin.sum_univ_six, row3l, row3r]
  simp
  push_cast; ring

theorem activeMoment_eq (p : Parameters) (k : ℕ) :
    p.activeMoment k = (p.f ^ 2) ^ k * ((p.unitMatrix ^ (2 * k)) (Sum.inl 0) (Sum.inl 0)).re := by
  unfold activeMoment physical
  rw [smul_pow, ← pow_mul, smul_pow, Matrix.smul_apply, smul_eq_mul]
  rw [show ((p.f : ℂ) ^ 2) ^ k = ((p.f ^ (2 * k) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.re_ofReal_mul, ← pow_mul]

/-- `M₁ = N`. -/
theorem moment1 (p : Parameters) : p.activeMoment 1 = p.Nn := by
  rw [activeMoment_eq, show 2 * 1 = 2 from rfl, M1_unit, Complex.ofReal_re]
  simp only [Nn, Hn]; ring

/-- `M₂ = N·A`, that is, `A = M₂/M₁ = N + Z_a`. -/
theorem moment2 (p : Parameters) : p.activeMoment 2 = p.Nn * p.An := by
  rw [activeMoment_eq, show 2 * 2 = 4 from rfl, M2_unit, Complex.ofReal_re]
  simp only [An, Nn, Zn, Qn, Hn]; ring

/-- `M₃ = N (A² + L)` with `L = HR/16 + uQ + Hℓ`. -/
theorem moment3 (p : Parameters) : p.activeMoment 3 = p.Nn * (p.An ^ 2 + p.Ln) := by
  rw [activeMoment_eq, show 2 * 3 = 6 from rfl, M3_unit, Complex.ofReal_re]
  simp only [An, Nn, Zn, Qn, Rn, Ln, un, ln, Hn]; ring

end
end Parameters
end GHUX.Spectral
