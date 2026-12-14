/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Support

/-!
# Rank of the integrated correction and Krylov matrix

The kernel of the matrix integral is identified with the common kernel of the free response and
with that of the observability matrix. It suffices that the support of the positive measure
contains as many distinct points as there are distinct eigenvalues of DDᵀ and that the integral
converges absolutely. The rank corresponds to the integrated block, without claiming anything
about pole masses or about convergence for a given weight.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Observability
open Matrix
open scoped ComplexConjugate

open GHUX.Sector GHUX.Smith MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise
variable {E S : Type*} [Fintype E] [Fintype S]
variable {L R T : Type*} [DecidableEq S] [DecidableEq T] [Fintype T]
variable [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
variable {b : S ⊕ T → ℂ} {μ : Measure PositiveLine}

theorem integrated_kernel (D : Matrix L R ℝ) (s : S → L) (t : T → R) (e : E → L)
    (hb : HalfPlane b) (hi : absolute (family D (Sum.map s t) (embed e) b) μ)
    (hs : Nonempty (Fin (count (gramD_pos D)) ↪ μ.support)) (z : E → ℂ) :
    let A := integrated D (Sum.map s t) (embed e) b μ
    (A *ᵥ z = 0 ↔
      ∀ x, 0 < x → field (bare D x) (Sum.map s t) (embed e) *ᵥ z = 0) ∧
    (A *ᵥ z = 0 ↔ observability D s t e *ᵥ z = 0) := by
  obtain ⟨f⟩ := hs
  let u := fun i => (f i).val.val
  have hu : Function.Injective u :=
    Subtype.val_injective.comp (Subtype.val_injective.comp f.injective)
  have hx : ∀ i, 0 < u i := fun i => (f i).val.property
  obtain ⟨h1,h2⟩ := field_tests D s t e z hu hx
  have he : integrated D (Sum.map s t) (embed e) b μ *ᵥ z = 0 ↔
      ∀ i, field (bare D (u i)) (Sum.map s t) (embed e) *ᵥ z = 0 :=
    ⟨fun hz i => support_zero hb hi hz (f i).property,
     fun hw => integrated_zero hb hi (h1.mp hw)⟩
  exact ⟨he.trans h1,he.trans h2⟩

theorem integrated_rank (D : Matrix L R ℝ) (s : S → L) (t : T → R) (e : E → L)
    (hb : HalfPlane b) (hi : absolute (family D (Sum.map s t) (embed e) b) μ)
    (hs : Nonempty (Fin (count (gramD_pos D)) ↪ μ.support)) :
    (integrated D (Sum.map s t) (embed e) b μ).rank = (observability D s t e).rank :=
  kernel_rank _ _ fun z => (integrated_kernel D s t e hb hi hs z).2

end GHUX.Observability
