/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.LinearAlgebra.Matrix.CauchyBinet
public import Formalizations.Physics.GHUX.SmithOrder

/-!
# Minimal orders of minors and matrix products

The size is encoded by any finite index R. Repeated indices are allowed, which only add null
minors, and the empty minimum equals infinity. The Cauchy–Binet bound for the product is obtained
from the general identity `CauchyBinet` of this repository.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Smith
open Matrix Filter
open scoped Topology ComplexConjugate

variable {S E I R : Type*} {x : ℝ} {f g : ℝ → ℂ}
variable [Fintype R] [DecidableEq R]
variable {A : ℝ → Matrix S E ℂ} {B : ℝ → Matrix E I ℂ}

def minor (A : ℝ → Matrix S E ℂ) (i : R → S) (j : R → E) (x : ℝ) :=
  ((A x).submatrix i j).det

def delta (R : Type*) [Fintype R] [DecidableEq R] (A : ℝ → Matrix S E ℂ) (x : ℝ) : ℕ∞ :=
  ⨅ (i : R → S) (j : R → E), analyticOrderAt (minor A i j) x

theorem delta_le (A : ℝ → Matrix S E ℂ) (x : ℝ) (i : R → S) (j : R → E) :
    delta R A x ≤ analyticOrderAt (minor A i j) x :=
  iInf_le_of_le i (iInf_le _ j)

theorem attained (h : delta R A x ≠ ⊤) :
    ∃ (i : R → S) (j : R → E), analyticOrderAt (minor A i j) x = delta R A x := by
  have hn : Nonempty (R → S) := by
    by_contra ht
    have := not_nonempty_iff.mp ht
    exact h (by simp [delta])
  have hm : Nonempty (R → E) := by
    by_contra ht
    have := not_nonempty_iff.mp ht
    exact h (by simp [delta])
  obtain ⟨i,hi⟩ := ENat.exists_eq_iInf
    (fun i : R → S => ⨅ j : R → E, analyticOrderAt (minor A i j) x)
  obtain ⟨j,hj⟩ := ENat.exists_eq_iInf (fun j : R → E => analyticOrderAt (minor A i j) x)
  exact ⟨i,j,hj.trans hi⟩

theorem delta_adjoint (R : Type*) [Fintype R] [DecidableEq R] (ha : Regular A x) :
    delta R (fun y => (A y)ᴴ) x = delta R A x := by
  have he (i : R → S) (j : R → E) :
      analyticOrderAt (minor (fun y => (A y)ᴴ) j i) x = analyticOrderAt (minor A i j) x := by
    rw [← order_conj (show AnalyticAt ℝ (minor A i j) x from (ha.minor i j).determinant)]
    congr 1
    funext y
    rw [minor,minor,← conjTranspose_submatrix,det_conjTranspose]
    rfl
  unfold delta
  simp_rw [he]
  exact iInf_comm

variable [Fintype E] [LinearOrder E]

def rows (s : {s : Finset E // s.card = Fintype.card R}) : R → E :=
  s.val.orderEmbOfFin s.property ∘ Fintype.equivFin R

private theorem cb (A : Matrix R E ℂ) (B : Matrix E R ℂ) :
    (A*B).det = ∑ s : {s : Finset E // s.card = Fintype.card R},
      (A.submatrix id (rows s)).det * (B.submatrix (rows s) id).det := by
  rw [Matrix.det_mul_cauchyBinet]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  · rw [← det_submatrix_equiv_self (Fintype.equivFin R),submatrix_submatrix]
    simp [rows]
  · rw [← det_submatrix_equiv_self (Fintype.equivFin R),submatrix_submatrix]
    simp [rows]

private theorem expanded (A : ℝ → Matrix S E ℂ) (B : ℝ → Matrix E I ℂ)
    (i : R → S) (j : R → I) :
    minor (fun y => A y * B y) i j =
      fun y => ∑ s : {s : Finset E // s.card = Fintype.card R},
        minor A i (rows s) y * minor B (rows s) j y := by
  funext y
  rw [minor,← submatrix_mul_equiv _ _ i (Equiv.refl E) j,cb]
  apply Finset.sum_congr rfl
  intro s _
  rfl

omit [LinearOrder E] in
theorem delta_product (R : Type*) [Fintype R] [DecidableEq R] (ha : Regular A x)
    (hb : Regular B x) : delta R A x + delta R B x ≤ delta R (fun y => A y*B y) x := by
  let : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  rw [expanded]
  apply order_sum
  intro s _
  have h1 : AnalyticAt ℝ (minor A i (rows s)) x := (ha.minor i (rows s)).determinant
  have h2 : AnalyticAt ℝ (minor B (rows s) j) x := (hb.minor (rows s) j).determinant
  rw [order_mul h1 h2]
  exact add_le_add (delta_le _ _ _ _) (delta_le _ _ _ _)

omit [Fintype E] [LinearOrder E] in
theorem compression_lower [Fintype S] (R : Type*) [Fintype R] [DecidableEq R]
    (ha : Regular A x) {T : ℝ → Matrix S S ℂ} (ht : Regular T x) :
    delta R A x + delta R A x ≤ delta R (fun y => (A y)ᴴ*T y*A y) x := by
  have hl := delta_product R ha.adj ht
  rw [delta_adjoint R ha] at hl
  exact (add_le_add_left ((le_self_add).trans hl) _).trans
    (delta_product R (ha.adj.product ht) ha)

end GHUX.Smith
