module

public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Extending lifts of an image basis by a basis of the integral kernel


## Results and constructions

* `DucciSplitBasis.exists_basis`
-/

@[expose] public section
namespace DucciSplitBasis

/-- Lift the prescribed image basis and complete the lifts by a kernel basis. -/
theorem exists_basis {n r : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (b : Module.Basis (Fin r) ℤ (LinearMap.range f)) :
    ∃ (k : ℕ) (B : Module.Basis (Fin r ⊕ Fin k) ℤ (Fin n → ℤ)),
      (∀ i : Fin r, f (B (.inl i)) = (b i).val) ∧ (∀ j : Fin k, f (B (.inr j)) = 0) := by
  let := Module.Free.of_basis b
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨e, _, he⟩ := f.rangeRestrict.exact_subtype_ker_map.splitSurjectiveEquiv
    (Submodule.subtype_injective _) ⟨s, hs⟩
  obtain ⟨k, ⟨c⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin n))
    (LinearMap.ker f.rangeRestrict)
  let E := (LinearEquiv.prodComm ℤ (LinearMap.range f) (LinearMap.ker f.rangeRestrict)).trans e.symm
  have hE (z : LinearMap.range f × LinearMap.ker f.rangeRestrict) : f (E z) = z.1.val := by
    have hz : f.rangeRestrict (E z) = z.1 :=
      (LinearMap.congr_fun he (E z)).trans (congrArg Prod.snd (e.apply_symm_apply z.swap))
    exact congrArg Subtype.val hz
  refine ⟨k, (b.prod c).map E, ?_, ?_⟩
  · intro i
    rw [Module.Basis.map_apply, hE, Module.Basis.prod_apply_inl_fst]
  · intro j
    rw [Module.Basis.map_apply, hE, Module.Basis.prod_apply_inr_fst]
    rfl

end DucciSplitBasis
