module
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Logic.Equiv.Fintype

/-!
# Aligning bases for the image of an integer matrix, including rank zero


## Results and constructions

* `DucciAlignBasis.align`
-/

@[expose] public section
namespace DucciAlignBasis
open Module

theorem align {n r k : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (sn : Basis.SmithNormalForm (LinearMap.range f) (Fin n) r)
    (B : Basis (Fin r ⊕ Fin k) ℤ (Fin n → ℤ))
    (hl : ∀ i, f (B (.inl i)) = (sn.bN i).val)
    (hr : ∀ j, f (B (.inr j)) = 0) :
    ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (s : Fin n → ℤ),
      ∀ i, f (b i) = s i • sn.bM i := by
  let e := B.indexEquiv sn.bM
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin r => e (.inl i)) sn.f (e.injective.comp Sum.inl_injective) sn.f.injective
  let q := e.trans σ
  let a : Fin r ⊕ Fin k → ℤ := Sum.elim sn.a (fun _ => 0)
  refine ⟨B.reindex q, fun i => a (q.symm i), ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := q.surjective i
  simp only [Basis.reindex_apply, q.symm_apply_apply]
  cases j with
  | inl i =>
    change f (B (.inl i)) = sn.a i • sn.bM (σ (e (.inl i)))
    rw [hl, sn.snf, hσ]
  | inr j =>
    change f (B (.inr j)) = (0 : ℤ) • _
    rw [hr, zero_smul]

end DucciAlignBasis
