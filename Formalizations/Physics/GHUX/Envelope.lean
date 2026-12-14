/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Columns
public import Formalizations.Physics.GHUX.Grading

/-!
# Envelope with a given Takagi factorization

The columns of U and their conjugates are the two orthonormal bases. The equality of the leakages
in the two copies, their relation to the heavy block and the uniform bound of the norm of the
propagator are proved. The active space must be invariant under conjugation and of dimension
equal to the chosen light group.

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
variable [DecidableEq ι] [FiniteDimensional ℂ E] [CompleteSpace E]
variable {J : E →ₛₗ[starRingEnd ℂ] E} {D : E →L[ℂ] E}

structure Takagi (P M : E →L[ℂ] E) (u w : OrthonormalBasis ι ℂ E)
    (m : ι → ℝ) (J : E →ₛₗ[starRingEnd ℂ] E) : Prop where
  iso : ∀ x, ‖J x‖ = ‖x‖
  inv : ∀ x, J (J x) = x
  real : ∀ x, P (J x) = J (P x)
  pair : ∀ i, J (u i) = w i
  nonneg : ∀ i, 0 ≤ m i
  col : ∀ i, M (u i) = (m i:ℂ) • w i

namespace Takagi

omit [CompleteSpace E] in
theorem commute (h : Takagi P M u w m J) (s : Finset ι) (x : E) :
    cut w s (J x) = J (cut u s x) := by
  rw [← u.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [map_smulₛₗ,h.pair,cut_eval,hi]

omit [CompleteSpace E] in
theorem same_leak (h : Takagi P M u w m J) (s : Finset ι) :
    leak P (cut w s) = leak P (cut u s) := by
  have he (x : E) : ‖((1-cut w s)*P) (J x)‖ = ‖((1-cut u s)*P) x‖ := by
    change ‖P (J x) - cut w s (P (J x))‖ = ‖P x - cut u s (P x)‖
    rw [h.real,h.commute,← map_sub,h.iso]
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← h.inv x,he,h.iso]
    exact ((1-cut u s)*P).le_opNorm _
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← he]
    exact (((1-cut w s)*P).le_opNorm _).trans (by rw [h.iso])

end Takagi

theorem heavy_block (h : Projection P) (u : OrthonormalBasis ι ℂ E) (s : Finset ι) :
    leak P (cut u s) = ‖P * cut u sᶜ‖ := by
  have he : 1 - cut u s = cut u sᶜ := by
    apply column_eq u
    intro i
    by_cases hi : i ∈ s <;> simp [cut_eval,hi]
  rw [leak,he,← norm_star ((cut u sᶜ)*P),star_mul,h.sym,(cut_orthogonal u sᶜ).sym]

def mixing (P : E →L[ℂ] E) (u : OrthonormalBasis ι ℂ E) (s : Finset ι) : ℝ :=
  ‖P * cut u sᶜ‖^2

theorem envelope (h : Graded P D V G) (ht : Takagi P (D+V) u w m J)
    (s : Finset ι) (hs : s.card = dim P) (hq : 0 < q) :
    q^2 * ‖block P (D+V) hq‖ ≤
      ‖V‖*min (mixing P u s) (1/2)*(1-min (mixing P u s) (1/2)) := by
  apply envelope_abstract h rfl (cut_orthogonal u s) (cut_orthogonal w s)
  · rw [cut_dim,hs]
  · rw [cut_dim,hs]
  · rw [heavy_block h.active,mixing]
  · rw [ht.same_leak,heavy_block h.active,mixing]
  · exact cut_intertwine ht.col s

end GHUX.Envelope
