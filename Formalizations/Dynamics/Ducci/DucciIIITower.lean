module
public import Formalizations.Dynamics.Ducci.DucciIIIFive
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Length-five fields with independent cyclotomic and radical levels


## Results and constructions

* `DucciIIITower.with_fields`
-/

@[expose] public section
namespace DucciIIITower
open IntermediateField DucciIIIFive IsCyclotomicExtension

theorem with_fields (k d : ℕ) (hd : 1 ≤ d) {P : Prop}
    (h : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      [Algebra F E] [IsCyclotomicExtension {5^d} ℚ F] (ζ z : F) (x y : E),
      IsPrimitiveRoot ζ (5^d) → IsPrimitiveRoot z 5 →
      x^(5^k) = 2 → y^(5^k) = algebraMap F E (epsilon z) →
      adjoin F ({x,y} : Set E) = ⊤ → P) : P := by
  let F := CyclotomicField (5^d) ℚ
  let L := AlgebraicClosure F
  have : IsCyclotomicExtension {5^d} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  let ζ := zeta (5^d) ℚ F
  let z := ζ^(5^(d-1))
  have hζ : IsPrimitiveRoot ζ (5^d) := zeta_spec (5^d) ℚ F
  have hz : IsPrimitiveRoot z 5 := hζ.pow (by positivity)
    (show 5^d = 5^(d-1)*5 by rw [← pow_succ, Nat.sub_add_cancel hd])
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (2 : L) (pow_pos (by decide : 0 < 5) k)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F L (epsilon z)) (pow_pos (by decide : 0 < 5) k)
  let E := adjoin F ({x,y} : Set L)
  have : FiniteDimensional F E := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral y)
  have : NumberField E := NumberField.of_module_finite F E
  let u : E := ⟨x, subset_adjoin F _ (by simp)⟩
  let v : E := ⟨y, subset_adjoin F _ (by simp)⟩
  refine h F E ζ z u v hζ hz ?_ ?_ ?_
  · apply E.val.injective
    rw [map_pow, map_ofNat]
    exact hx
  · apply E.val.injective
    rw [map_pow]
    exact hy
  · apply lift_injective E
    rw [lift_adjoin, lift_top, Set.image_pair]

end DucciIIITower
