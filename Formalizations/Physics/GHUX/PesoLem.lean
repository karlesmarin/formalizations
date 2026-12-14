/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoRank

/-!
# `lem:peso` complete (GHU X, T8)

Injectivity (`phi_injOn`) and rank five of the differential (`fderiv_phi_inj`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral.Parameters (phi ConsBox)

theorem lem_peso_proof :
    Set.InjOn phi ConsBox ∧
      ∀ x ∈ ConsBox,
        Module.finrank ℝ
          (LinearMap.range ((fderiv ℝ phi x : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) :
            (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))) = 5 := by
  refine ⟨phi_injOn, fun x hx => ?_⟩
  have hinj : Function.Injective
      (((fderiv ℝ phi x : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))) :=
    fderiv_phi_inj x hx
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

end GHUX.Spectral.Peso
