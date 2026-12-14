/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Angle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Singular columns, projectors and finite selection

From two orthonormal bases and a family of real coefficients, the spectral projectors onto
subsets of columns are constructed. The dimension is their cardinal, and the pairing of the
columns implies the adjoint identity. The eigenvalues are not assumed to be distinct.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
noncomputable section
namespace GHUX.Envelope
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] 
variable {P L K : (E →L[ℂ] E)} {x y : E}
variable {M V G : E →L[ℂ] E} {q d : ℝ}
variable {ι : Type*} [Fintype ι]
variable {u w : OrthonormalBasis ι ℂ E} {m : ι → ℝ}

theorem column_eq (u : OrthonormalBasis ι ℂ E) (h : ∀ i, L (u i) = K (u i)) : L = K := by
  ext x
  rw [← u.sum_repr x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

theorem column_star [CompleteSpace E] (hm : ∀ i, M (u i) = (m i:ℂ) • w i) (i : ι) :
    star M (w i) = (m i:ℂ) • u i := by
  classical
  apply u.repr.injective
  ext j : 1
  rw [u.repr_apply_apply,u.repr_apply_apply,star_eq_adjoint,adjoint_inner_right,
    hm,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    orthonormal_iff_ite.mp w.orthonormal,orthonormal_iff_ite.mp u.orthonormal]
  by_cases hj : j = i <;> simp [hj]

theorem parseval (u : OrthonormalBasis ι ℂ E) (x : E) :
    ‖x‖^2 = ∑ i, ‖u.repr x i‖^2 := by
  conv_lhs => rw [← u.repr.norm_map x,EuclideanSpace.norm_sq_eq]

theorem singular_energy [CompleteSpace E] (hm : ∀ i, M (u i) = (m i:ℂ) • w i) (x : E) :
    ‖M x‖^2 = ∑ i, (m i)^2*‖u.repr x i‖^2 := by
  rw [parseval w]
  apply Finset.sum_congr rfl
  intro i _
  rw [w.repr_apply_apply,← adjoint_inner_left M x (w i),← star_eq_adjoint,column_star hm,
    inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,u.repr_apply_apply]

variable [DecidableEq ι] [FiniteDimensional ℂ E]

def cut (u : OrthonormalBasis ι ℂ E) (s : Finset ι) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (u.toBasis.constr ℂ (fun i => if i ∈ s then u i else 0))

theorem cut_eval (u : OrthonormalBasis ι ℂ E) (s : Finset ι) (i : ι) :
    cut u s (u i) = if i ∈ s then u i else 0 :=
  u.toBasis.constr_basis ℂ (fun i => if i ∈ s then u i else 0) i

theorem cut_dim (u : OrthonormalBasis ι ℂ E) (s : Finset ι) :
    dim (cut u s) = s.card := by
  let f : ι → E := fun i => if i ∈ s then u i else 0
  let g : s → E := fun i => u i
  have he : Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range g) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i ∈ s
      · rw [show f i = u i by simp [f,hi]]
        exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
      · rw [show f i = 0 by simp [f,hi]]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.subset_span
      exact ⟨i,by simp [g,f,i.property]⟩
  have hg : LinearIndependent ℂ g := u.orthonormal.linearIndependent.comp _ Subtype.val_injective
  change Module.finrank ℂ (u.toBasis.constr ℂ f).range = _
  rw [u.toBasis.constr_range,he,finrank_span_eq_card hg,Fintype.card_coe]

theorem cut_intertwine (hm : ∀ i, M (u i) = (m i:ℂ) • w i) (s : Finset ι) :
    cut w s * M = M * cut u s := by
  apply column_eq u
  intro i
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hm,map_smul,cut_eval,cut_eval]
  split <;> simp [hm]

variable [CompleteSpace E]

theorem cut_orthogonal (u : OrthonormalBasis ι ℂ E) (s : Finset ι) : Projection (cut u s) where
  sym := by
    let m : ι → ℝ := fun i => if i ∈ s then 1 else 0
    have hh (i : ι) : cut u s (u i) = (m i:ℂ) • u i := by
      by_cases hi : i ∈ s <;> simp [cut_eval,m,hi]
    exact column_eq u fun i => (column_star hh i).trans (hh i).symm
  idem := by
    have hh : cut u s * cut u s = cut u s := by
      apply column_eq u
      intro i
      by_cases hi : i ∈ s <;> simp [cut_eval,hi]
    intro x
    rw [← mul_apply_eq_comp,hh]

theorem cut_repr (u : OrthonormalBasis ι ℂ E) (s : Finset ι) (x : E) (i : ι) :
    u.repr (cut u s x) i = if i ∈ s then u.repr x i else 0 := by
  rw [u.repr_apply_apply,u.repr_apply_apply,← (cut_orthogonal u s).flip,cut_eval]
  split <;> simp

end GHUX.Envelope
