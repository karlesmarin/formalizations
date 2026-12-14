/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralCenter
public import Formalizations.Physics.GHUX.SpectralIntervals
public import Formalizations.Physics.GHUX.SpectralWeyl

/-!
# The Hermitian matrix before and after the insertions

The Hermitian character of the model with real parameters, the diagonal form of the perturbation
and the characteristic polynomial in the conservative limit are checked. The comparison of
eigenvalues is index by index.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open Matrix GHUX.RingMatrix GHUX.Spectral.Gap
open scoped ComplexConjugate

noncomputable section

variable (p : Parameters)

def initial : Parameters := { p with a := 0, b := 0 }

def insertion : Site → ℝ :=
  Sum.elim (fun i => if i = 4 then p.a else 0) (fun j => if j = 3 then p.b else 0)

def Dmatrix := coupling p.m p.t p.q p.r

theorem real_matrix (i : Fin 7) (j : Fin 6) :
    conj (p.Dmatrix i j) = p.Dmatrix i j := by
  have h₂ : conj (2:ℂ) = 2 := by simpa using Complex.conj_ofReal 2
  have h₄ : conj (4:ℂ) = 4 := by simpa using Complex.conj_ofReal 4
  fin_cases i <;> fin_cases j <;>
    norm_num [Dmatrix,coupling,bond,GHUX.Sparse.value,h₂,h₄,one_div]

theorem adjoint : p.Dmatrixᴴ = p.Dmatrixᵀ := by
  ext i j
  exact real_matrix p j i

theorem hermitian : p.unitMatrix.IsHermitian := by
  change p.unitMatrixᴴ = p.unitMatrix
  ext i j
  rw [conjTranspose_apply,Complex.star_def]
  rcases i with i|i <;> rcases j with j|j
  · simp [unitMatrix,model,GHUX.Propagator.mass,RingMatrix.p,diagonal_apply,eq_comm]
    split_ifs <;> simp_all
  · exact p.real_matrix i j
  · exact p.real_matrix j i
  · simp [unitMatrix,model,GHUX.Propagator.mass,rsite,diagonal_apply,eq_comm]
    split_ifs <;> simp_all

theorem shifted_matrix :
    p.unitMatrix = p.initial.unitMatrix + diagonal (fun i => (p.insertion i:ℂ)) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [unitMatrix,model,GHUX.Propagator.mass,RingMatrix.p,rsite,initial,
      insertion,diagonal_apply]
  all_goals split_ifs <;> simp_all

theorem initial_eval (x : ℝ) :
    p.initial.unitMatrix.charpoly.eval (x:ℂ) = (x*gram p (x^2):ℝ) := by
  rw [centered]
  simp only [emit,center,gram,base,initial,D,F,I,N,P,Q,R,s,v,A,h]
  push_cast
  ring

def levels : Fin 13 → ℝ := Weyl.levels p.hermitian (by simp)

theorem shift_bound (hp : Box p) (j : Fin 13) :
    p.initial.levels j ≤ p.levels j ∧
    p.levels j ≤ p.initial.levels j + 1/5000 := by
  apply Weyl.sandwich p.initial.hermitian p.hermitian (by simp : Fintype.card Site = 13)
    p.insertion _ _ p.shifted_matrix j
  rintro (i|i)
  · by_cases hi : i = 4
    · simpa [insertion,hi] using hp.a
    · norm_num [insertion,hi]
  · by_cases hi : i = 3
    · simp [insertion,hi]
      exact ⟨hp.b.1,hp.b.2.trans (by norm_num)⟩
    · norm_num [insertion,hi]

end
end Parameters
end GHUX.Spectral
