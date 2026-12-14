/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralCenter
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Physical coefficients and centered coordinates

The binomial expansion gives the coefficients of the reciprocal polynomial before applying the
scale. The identity is proved for each index between 0 and 13, without restrictions on the seven
parameters.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open Polynomial Finset Matrix

noncomputable def poly (A : ℝ) (c : ℕ → ℝ) :=
  ∑ k ∈ range 14, Polynomial.monomial (13-k) (raw A c k : ℂ)

set_option maxHeartbeats 1600000 in
theorem eval_poly (A : ℝ) (c : ℕ → ℝ) (z : ℂ) :
    (poly A c).eval z = emit A c z := by
  rw [poly,eval_finsetSum]
  simp only [eval_monomial,emit,sum_range_succ,range_zero,
    sum_empty,raw,Nat.reduceSub]
  push_cast
  ring

theorem charpoly_poly (p : Parameters) :
    p.unitMatrix.charpoly = poly p.A p.center := by
  apply Polynomial.funext
  intro z
  rw [centered,eval_poly]

private theorem raw_at (A : ℝ) (c : ℕ → ℝ) {k : ℕ} (hk : k ≤ 13) :
    (poly A c).coeff (13-k) = (raw A c k : ℂ) := by
  rw [poly,finsetSum_coeff]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [coeff_monomial,ite_eq_left rfl]
  · intro j hj hjk
    have := mem_range.mp hj
    rw [coeff_monomial,ite_eq_right (by omega)]

private theorem rev_at {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hc : Fintype.card ι = 13) {k : ℕ} (hk : k ≤ 13) :
    A.charpolyRev.coeff k = A.charpoly.coeff (13-k) := by
  rw [← Matrix.reverse_charpoly,coeff_reverse,Matrix.charpoly_natDegree_eq_dim,hc,revAt_le hk]

private theorem coeff_of_poly {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hc : Fintype.card ι = 13) (A : ℝ) (c : ℕ → ℝ)
    (he : M.charpoly = poly A c) {k : ℕ} (hk : k ≤ 13) :
    M.charpolyRev.coeff k = (raw A c k : ℂ) := by
  rw [rev_at M hc hk, he,raw_at A c hk]

theorem raw_coeff (p : Parameters) {k : ℕ} (hk : k ≤ 13) :
    p.unitMatrix.charpolyRev.coeff k = (raw p.A p.center k : ℂ) :=
  coeff_of_poly p.unitMatrix (by simp)
    p.A p.center p.charpoly_poly hk

end Parameters
end GHUX.Spectral
