module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Formalizations.Dynamics.Ducci.DucciSmithTransport

/-!
# Joint return counts from an integral diagonalization of the return matrix


## Results and constructions

* `DucciJointTheorem.relation_mem_kernel_iff`
* `DucciJointTheorem.joint`
-/

@[expose] public section

namespace DucciJointTheorem

def reduceMatrix {n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) (ZMod m) :=
  fun i j => A i j

def relationMatrix {n : ℕ} (m : ℕ)
    (D H : Matrix (Fin n) (Fin n) ℤ) (e β : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod m) :=
  reduceMatrix m (D ^ e - H ^ β)

def matrixHom {n : ℕ} (m : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod m)) :
    (Fin n → ZMod m) →+ (Fin n → ZMod m) where
  toFun v := Matrix.mulVec A v
  map_zero' := by simp
  map_add' v w := by simp [Matrix.mulVec_add]

def relationHom {n : ℕ} (m : ℕ)
    (D H : Matrix (Fin n) (Fin n) ℤ) (e β : ℕ) :
    (Fin n → ZMod m) →+ (Fin n → ZMod m) :=
  matrixHom m (relationMatrix m D H e β)

noncomputable def jointCount {n : ℕ} (m : ℕ)
    (D H : Matrix (Fin n) (Fin n) ℤ) (e β : ℕ) : ℕ :=
  Nat.card (relationHom m D H e β).ker

def smithProduct {n : ℕ} (m : ℕ) (s : Fin n → ℤ) : ℕ :=
  ∏ i, Nat.gcd m (Int.natAbs (s i))

theorem relation_mem_kernel_iff {n : ℕ} (m : ℕ)
    (D H : Matrix (Fin n) (Fin n) ℤ) (e β : ℕ)
    (v : Fin n → ZMod m) :
    v ∈ (relationHom m D H e β).ker ↔
      Matrix.mulVec (relationMatrix m D H e β) v = 0 := by
  rfl

/-- Any integral unimodular diagonalization suffices, including Smith form. -/
theorem joint
    {n m : ℕ} (hm : 0 < m)
    (D H : Matrix (Fin n) (Fin n) ℤ) (e β : ℕ)
    (s : Fin n → ℤ)
    (U V : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (hSmith : U.val * (D ^ e - H ^ β) * V.val = Matrix.diagonal s) :
    jointCount m D H e β = ∏ i, Nat.gcd m (Int.natAbs (s i)) := by
  let r : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) (ZMod m) :=
    (Int.castRingHom (ZMod m)).mapMatrix
  refine DucciSmithTransport.smith_kernel_card hm (r (D ^ e - H ^ β))
    (r (Matrix.diagonal s)) (r U) (r V) (r ↑U⁻¹) (r ↑V⁻¹) s ?_ ?_ ?_ ?_ ?_
  · rw [← map_mul, ← map_mul, hSmith]
  · rw [← map_mul, Units.inv_mul, map_one]
  · rw [← map_mul, Units.inv_mul, map_one]
  · rw [← map_mul, Units.mul_inv, map_one]
  · ext i j
    change ((Matrix.diagonal s i j : ℤ) : ZMod m) = _
    by_cases h : i = j <;> simp [Matrix.diagonal, h]

end DucciJointTheorem
