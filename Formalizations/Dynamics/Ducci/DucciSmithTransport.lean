module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Formalizations.Dynamics.Ducci.DucciSmithKernel

/-!
# Invariance of the modular kernel count under unimodular transformations


## Results and constructions

* `DucciSmithTransport.kernel_card_eq`
* `DucciSmithTransport.smith_kernel_card`
-/

namespace DucciSmithTransport

@[expose] public section

open scoped Matrix

def kernelSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod m)) : Type :=
  {x : Fin n → ZMod m // A *ᵥ x = 0}

private def transportEquiv {n m : ℕ}
    (A S U V Ui Vi : Matrix (Fin n) (Fin n) (ZMod m))
    (hS : U * A * V = S)
    (hUi : Ui * U = 1) (hVleft : Vi * V = 1) (hVright : V * Vi = 1) :
    kernelSet S ≃ kernelSet A where
  toFun x := ⟨V *ᵥ x.1, by
    have hx := congrArg (fun z => Ui *ᵥ z) x.2
    have hmat : Ui * (U * A * V) = A * V := by
      rw [Matrix.mul_assoc U A V, ← Matrix.mul_assoc Ui U (A * V), hUi,
        one_mul]
    have hx' : Ui *ᵥ ((U * A * V) *ᵥ x.1) = Ui *ᵥ 0 := by
      simpa [hS] using hx
    simp only [Matrix.mulVec_mulVec] at hx'
    rw [hmat] at hx'
    simpa using hx'⟩
  invFun x := ⟨Vi *ᵥ x.1, by
    have hx := congrArg (fun z => U *ᵥ z) x.2
    simpa [← hS, Matrix.mulVec_mulVec, Matrix.mul_assoc, hVright] using hx⟩
  left_inv x := by
    apply Subtype.ext
    change Vi *ᵥ (V *ᵥ x.1) = x.1
    simp only [Matrix.mulVec_mulVec, hVleft, Matrix.one_mulVec]
  right_inv x := by
    apply Subtype.ext
    change V *ᵥ (Vi *ᵥ x.1) = x.1
    simp only [Matrix.mulVec_mulVec, hVright, Matrix.one_mulVec]

theorem kernel_card_eq {n m : ℕ}
    (A S U V Ui Vi : Matrix (Fin n) (Fin n) (ZMod m))
    (hS : U * A * V = S)
    (hUi : Ui * U = 1) (hVleft : Vi * V = 1) (hVright : V * Vi = 1) :
    Nat.card (kernelSet S) = Nat.card (kernelSet A) := by
  exact Nat.card_congr (transportEquiv A S U V Ui Vi hS hUi hVleft hVright)

theorem smith_kernel_card {n m : ℕ} (hm : 0 < m)
    (A S U V Ui Vi : Matrix (Fin n) (Fin n) (ZMod m))
    (s : Fin n → ℤ)
    (hS : U * A * V = S)
    (hUi : Ui * U = 1) (hVleft : Vi * V = 1) (hVright : V * Vi = 1)
    (hdiag : S = Matrix.diagonal (fun i => (s i : ZMod m))) :
    Nat.card (kernelSet A) = ∏ i, Nat.gcd m (s i).natAbs := by
  rw [← kernel_card_eq A S U V Ui Vi hS hUi hVleft hVright]
  rw [hdiag]
  let e : kernelSet (Matrix.diagonal (fun i => (s i : ZMod m))) ≃
      {x : Fin n → ZMod m // ∀ i, s i • x i = 0} := {
    toFun := fun x => ⟨x.1, by
      intro i
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, zsmul_eq_mul] using
        congrFun x.2 i⟩
    invFun := fun x => ⟨x.1, by
      funext i
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, zsmul_eq_mul] using x.2 i⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }
  rw [Nat.card_congr e]
  exact DucciSmithKernel.diagonal_kernel_card m n hm s

end
