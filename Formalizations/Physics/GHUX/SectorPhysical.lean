/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Propagator
public import Formalizations.Physics.GHUX.SectorSites

/-!
# From the block with phase to the physical propagator

The matrix of T14 is identified with a diagonal congruence of the permuted matrix of T13. The
diagonal scalar equals one on the active ones and the inverse preserves exactly their entries.
The conclusion uses D real and x positive.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Sector
open Matrix
open scoped ComplexConjugate

variable {S E I : Type*} [Fintype S] [Fintype E] [Fintype I]
variable [DecidableEq S] [DecidableEq I]
variable {p : ℂ} {b : S → ℂ} {j : S → ℝ} {g : I → ℝ}
variable {H : Matrix I I ℝ} {q : ℝ}

open GHUX.Minors GHUX.Propagator

def scatter (s : S → I) (b : S → ℂ) : I → ℂ :=
  fun i => ∑ k, if i = s k then b k else 0

omit [Fintype I] in
theorem scatter_diag (s : S → I) (b : S → ℂ) :
    pick s * diagonal b * (pick s)ᴴ = diagonal (scatter s b) := by
  ext i k
  rw [Matrix.mul_apply,diagonal_apply,scatter]
  split
  · subst k
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_diagonal]
    by_cases hz : i = s l <;> simp [pick,Matrix.one_apply,hz]
  · rename_i hn
    apply Finset.sum_eq_zero
    intro l _
    rw [mul_diagonal]
    by_cases hz : i = s l
    · have hk : k ≠ s l := fun he => hn (hz.trans he.symm)
      simp [pick,Matrix.one_apply,hk]
    · simp [pick,Matrix.one_apply,hz]

omit [Fintype I] [DecidableEq S] in
theorem scatter_star (s : S → I) (b : S → ℂ) :
    scatter s (fun i => conj (b i)) = star (scatter s b) := by
  funext i
  simp [scatter,apply_ite (conj : ℂ → ℂ)]

variable {L R : Type*} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]

def leftMass (u : L ⊕ R → ℂ) : L → ℂ := fun i => u (.inl i)
def rightMass (u : L ⊕ R → ℂ) : R → ℂ := fun i => -conj (u (.inr i))

def rotation : ((L ⊕ R) ⊕ (L ⊕ R)) → ℂ :=
  Sum.elim (Sum.elim (fun _ => 1) (fun _ => Complex.I))
    (Sum.elim (fun _ => 1) (fun _ => Complex.I))

theorem rotate (D : Matrix L R ℝ) (x : ℝ) (s : S → L ⊕ R) (b : S → ℂ) :
    let u := scatter s b
    dressed (liftReal (bipartite (Real.sqrt x) D)) (pick s) b =
      diagonal rotation *
        doubled (crossing (liftReal D) x) (source (leftMass u) (rightMass u))
          (star (source (leftMass u) (rightMass u))) * diagonal rotation := by
  rw [dressed,scatter_diag,scatter_diag,scatter_star]
  dsimp only
  have hi (z : ℂ) : Complex.I*z*Complex.I = -z := by
    rw [mul_comm Complex.I z,mul_assoc,Complex.I_mul_I,mul_neg_one]
  ext ((i|i)|(i|i)) ((k|k)|(k|k)) <;>
    rw [mul_diagonal,diagonal_mul] <;>
    simp [rotation,source,leftMass,rightMass,crossing,shift,bipartite,doubled,liftReal,
      diagonal_apply,Matrix.one_apply,Matrix.conjTranspose_apply] <;>
    (try split_ifs) <;> first | exact mul_comm _ _ | simp_all [← mul_assoc,Complex.I_mul_I]
  all_goals exact mul_comm _ _

private theorem rot_inv :
    (diagonal (rotation (L := L) (R := R)))⁻¹ = diagonal (fun i => (rotation i)⁻¹) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  have hn (i : (L ⊕ R) ⊕ (L ⊕ R)) : rotation i ≠ 0 := by
    rcases i with (_|_)|(_|_) <;> simp [rotation,Complex.I_ne_zero]
  simp [hn,diagonal_one]

omit [Fintype E] in
theorem physical_matrix (D : Matrix L R ℝ) {x : ℝ} (hx : 0 < x)
    (s : S → L ⊕ R) (e : E → L) (b : S → ℂ) :
    let u := scatter s b
    let a : E → L ⊕ R := fun i => .inl (e i)
    observed (bipartite (Real.sqrt x) D) s a b =
      (amplitude (mass (liftReal D) (leftMass u) (rightMass u)) x).submatrix a a := by
  dsimp only
  rw [observed,active,selected,rotate,Matrix.mul_inv_rev,Matrix.mul_inv_rev,rot_inv]
  ext i k
  rw [submatrix_apply,submatrix_apply]
  rw [toBlocks₁₁,Matrix.of_apply,diagonal_mul,mul_diagonal,doubled_entry _ _ _ hx]
  simp [rotation]

end GHUX.Sector
