module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic

/-!
# The cardinality of a diagonal kernel over a finite residue ring


## Results and constructions

* `DucciSmithKernel.diagonal_kernel_card`
-/

namespace DucciSmithKernel

@[expose] public section

private def coordinateKernel (m : ℕ) (s : ℤ) : Type :=
  {x : ZMod m // s • x = 0}

private def diagonalKernelEquiv (m r : ℕ) (s : Fin r → ℤ) :
    {x : Fin r → ZMod m // ∀ i, s i • x i = 0} ≃
      (∀ i, coordinateKernel m (s i)) where
  toFun x i := ⟨x.1 i, x.2 i⟩
  invFun y := ⟨fun i => (y i).1, fun i => (y i).2⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl

private lemma coordinateKernel_card (m : ℕ) (hm : 0 < m) (s : ℤ) :
    Nat.card (coordinateKernel m s) = Nat.gcd m s.natAbs := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hpred : ∀ x : ZMod m, s • x = 0 ↔ s.natAbs • x = 0 := by
    intro x
    cases s with
    | ofNat n => simp
    | negSucc n =>
        rw [negSucc_zsmul]
        simp
  let e : coordinateKernel m s ≃ {x : ZMod m // s.natAbs • x = 0} :=
    { toFun := fun x => ⟨x.1, (hpred x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hpred x.1).mpr x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  rw [Nat.card_congr e]
  simpa [coordinateKernel] using
    (IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) s.natAbs)

theorem diagonal_kernel_card (m r : ℕ) (hm : 0 < m) (s : Fin r → ℤ) :
    Nat.card {x : Fin r → ZMod m // ∀ i, s i • x i = 0} =
      ∏ i, Nat.gcd m (s i).natAbs := by
  rw [Nat.card_congr (diagonalKernelEquiv m r s), Nat.card_pi]
  simp_rw [coordinateKernel_card m hm]

end
