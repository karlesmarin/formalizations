/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasModel

/-!
# Parity `G(α,β) = G(-α,-β)` (GHU X, T12, premise H2)

With `S = diag(1_7, -1_6)`: `𝓜(-α,-β) = -S 𝓜(α,β) S`, hence `A = 𝓜²` is conjugated, so is
`(1+xA)⁻¹`, and the entry `νν` (with `S_νν = 1`) does not change:
`Gfun (-α,-β) = Gfun (α,β)` for every real `x`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open GHUX.Spectral GHUX.RingMatrix Matrix

noncomputable section

/-- `S = diag(1,…,1,-1,…,-1)`. -/
def Smat : Matrix Site Site ℂ := diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => (-1 : ℂ)))

theorem Smat_mul : Smat * Smat = 1 := by
  unfold Smat
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rcases i with i | i <;> simp

theorem Smat_inv : Smat⁻¹ = Smat := by
  apply Matrix.inv_eq_right_inv
  exact Smat_mul

theorem Smat_conj_apply (M : Matrix Site Site ℂ) (i j : Site) :
    (Smat * M * Smat) i j =
      Sum.elim (fun _ => (1 : ℂ)) (fun _ => (-1 : ℂ)) i * M i j *
        Sum.elim (fun _ => (1 : ℂ)) (fun _ => (-1 : ℂ)) j := by
  simp [Smat]

/-- The parameters with `h ↦ -h`. -/
def pneg (p : Parameters) : Parameters := { p with a := -p.a, b := -p.b }

theorem physical_pneg (p : Parameters) : (pneg p).physical = -(Smat * p.physical * Smat) := by
  ext i j
  rw [Matrix.neg_apply, Smat_conj_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [pneg, Parameters.physical, Parameters.unitMatrix, model, GHUX.Propagator.mass,
      RingMatrix.p, diagonal_apply]
    try (split_ifs <;> simp)
  · simp [pneg, Parameters.physical, Parameters.unitMatrix, model, GHUX.Propagator.mass]
  · simp [pneg, Parameters.physical, Parameters.unitMatrix, model, GHUX.Propagator.mass]
  · simp [pneg, Parameters.physical, Parameters.unitMatrix, model, GHUX.Propagator.mass, rsite,
      diagonal_apply]

theorem Gfun_even (p : Parameters) (x : ℝ) : Gfun (pneg p) x = Gfun p x := by
  have hS := Smat_mul
  have hA : (pneg p).physical ^ 2 = Smat * p.physical ^ 2 * Smat := by
    rw [physical_pneg, neg_sq, pow_two, pow_two]
    calc Smat * p.physical * Smat * (Smat * p.physical * Smat)
        = Smat * p.physical * (Smat * Smat) * p.physical * Smat := by
          simp only [Matrix.mul_assoc]
      _ = Smat * (p.physical * p.physical) * Smat := by
          rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hX : (1 : Matrix Site Site ℂ) + (x : ℂ) • (pneg p).physical ^ 2 =
      Smat * ((1 : Matrix Site Site ℂ) + (x : ℂ) • p.physical ^ 2) * Smat := by
    rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS, Matrix.mul_smul, Matrix.smul_mul]
  unfold Gfun
  rw [hX, hA, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Smat_inv]
  have : Smat * p.physical ^ 2 * Smat *
      (Smat * (((1 : Matrix Site Site ℂ) + (x : ℂ) • p.physical ^ 2)⁻¹ * Smat)) =
      Smat * (p.physical ^ 2 * ((1 : Matrix Site Site ℂ) + (x : ℂ) • p.physical ^ 2)⁻¹) * Smat := by
    calc _ = Smat * p.physical ^ 2 * (Smat * Smat) *
          ((1 : Matrix Site Site ℂ) + (x : ℂ) • p.physical ^ 2)⁻¹ * Smat := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this, Smat_conj_apply]
  simp

end

end GHUX.Muestras
