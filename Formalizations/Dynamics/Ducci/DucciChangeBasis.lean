module

public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Unimodular matrix factors from integral bases for a diagonal map


## Results and constructions

* `DucciChangeBasis.diagonalize`
-/

@[expose] public section
namespace DucciChangeBasis

variable {n : ℕ}

/-- Two integral bases in which the map acts diagonally yield unimodular matrices.
The inverse of each change of basis is the change in the opposite direction. -/
theorem diagonalize (A : Matrix (Fin n) (Fin n) ℤ)
    (b c : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (s : Fin n → ℤ)
    (h : ∀ i, A.mulVec (b i) = s i • c i) :
    ∃ U V : (Matrix (Fin n) (Fin n) ℤ)ˣ, U.val * A * V.val = Matrix.diagonal s := by
  let e := Pi.basisFun ℤ (Fin n)
  refine ⟨⟨c.toMatrix e, e.toMatrix c, c.toMatrix_mul_toMatrix_flip e,
    e.toMatrix_mul_toMatrix_flip c⟩,
    ⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b,
      b.toMatrix_mul_toMatrix_flip e⟩, ?_⟩
  change c.toMatrix e * A * e.toMatrix b = Matrix.diagonal s
  rw [basis_toMatrix_mul c e e, linearMap_toMatrix_mul_basis_toMatrix]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply, h j,
    map_smul, c.repr_self, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst i
    simp
  · simp [hij]

end DucciChangeBasis
