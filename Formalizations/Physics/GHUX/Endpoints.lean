/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.GraphSpectrum

/-!
# Necessity of the endpoints of the singular spectrum

In dimension three, the two projections have the same nullity. If the spectrum is ordered,
singularity forces the two endpoints 0 and 1 with an interior entry. The argument uses the exact
cardinalities of the diagonal supports.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {l : Bool} {r : Fin 3 → ℝ} {a b c u v w : ℂ}

def Endpoints (x : Fin 3 → ℝ) :=
  x 0 = 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ x 2 = 1

variable {x : Fin 3 → ℝ} {M N D : Matrix (Fin 3) (Fin 3) ℂ}
variable {k : Fin 3 → Fin 4}

theorem singular_endpoints (ho : Monotone x) (h : Local l k M N D)
    (hx : Mᴴ*M = realDiag x) (hd : D.det = 0) : Endpoints x := by
  obtain ⟨ha,hb,_⟩ := h.split hd
  have he := h.second_gram hx
  have hh := h.bounds hx
  have hm := congrArg Matrix.det hx.symm
  have hn := congrArg Matrix.det he.symm
  rw [realDiag,det_diagonal,det_mul,ha,mul_zero] at hm
  rw [realDiag,det_diagonal,det_mul,hb,mul_zero] at hn
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hm
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hn
  rw [Complex.ofReal_eq_zero] at hi hj
  have h0 := (ho (Fin.zero_le i)).trans hi.le
  have h2 := ho (by omega : j ≤ 2)
  have hz : x 0 = 0 := h0.antisymm (hh _).1
  have ht : x 2 = 1 := (hh _).2.antisymm (by linarith)
  have hr := h.ranks.1.trans h.ranks.2.symm
  rw [← rank_conjTranspose_mul_self M,← rank_conjTranspose_mul_self N,hx,he,
    realDiag,realDiag,rank_diagonal,rank_diagonal,Fintype.card_subtype,
    Fintype.card_subtype,Finset.card_filter,Finset.card_filter,
    Fin.sum_univ_three,Fin.sum_univ_three] at hr
  refine ⟨hz,?_,?_,ht⟩
  · apply (hh 1).1.lt_of_ne
    intro hy
    norm_num [hz,ht,hy.symm] at hr
  · apply (hh 1).2.lt_of_ne
    intro hy
    norm_num [hz,ht,hy] at hr

theorem regular_interior (h : Local l k M N D) (hx : Mᴴ*M = realDiag x)
    (hd : D.det ≠ 0) : Interior x := by
  obtain ⟨ha,hb,_⟩ := h.regular hd
  have he := h.second_gram hx
  have hh := h.bounds hx
  have hm : (realDiag x).det ≠ 0 := by
    rw [← hx,det_mul,det_conjTranspose,Complex.star_def]
    exact mul_ne_zero (by simpa using ha) ha
  have hn : (realDiag (fun i => 1 - x i)).det ≠ 0 := by
    rw [← he,det_mul,det_conjTranspose,Complex.star_def]
    exact mul_ne_zero (by simpa using hb) hb
  rw [realDiag,det_diagonal,Finset.prod_ne_zero_iff] at hm hn
  intro i
  have hp := hm i (Finset.mem_univ _)
  have hq := hn i (Finset.mem_univ _)
  rw [Complex.ofReal_ne_zero] at hp hq
  exact ⟨(hh i).1.lt_of_ne hp.symm,(hh i).2.lt_of_ne (Ne.symm (sub_ne_zero.mp hq))⟩

end GHUX.Boundary
