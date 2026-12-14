/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoRank
public import Formalizations.Physics.GHUX.PesoNewtonR
public import Formalizations.Physics.GHUX.PesoLipChain
public import Formalizations.Physics.GHUX.InverseLipschitz

/-!
# `th:peso` (1), global Lipschitz inverse (GHU X, T8)

`ConsBox` is compact, `phi` is `C¹` with injective differential (`fderiv_phi_inj`) and injective on
`ConsBox` (`phi_injOn`): `exists_inverse_lipschitz` gives the Lipschitz inverse of `phi`. The step from
`phi` to the power sums `sqSum` is Newton with bounds (`newton_real`, `lip_chain`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (phi coord ConsBox Za sqSum Conservative phi_coord coordDist dataDist1)

theorem consBox_compact : IsCompact ConsBox := by
  let S : Set (Fin 5 → ℝ) := Set.pi Set.univ (fun i => Set.Icc
    (![(500:ℝ), 2/5, 1/10, 1/5, 0] i) (![(5000:ℝ), 6/5, 2/5, 1/2, 1/25] i))
  have hS : IsCompact S := isCompact_univ_pi (fun i => isCompact_Icc)
  let g : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun y => ![y 0, y 1, y 2, y 3, y 4 ^ 2]
  have hg : Continuous g := by
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp [g] <;> fun_prop
  have himg : ConsBox = g '' S := by
    ext x
    constructor
    · rintro ⟨p, hp, cp, rfl⟩
      refine ⟨![p.f, p.t, p.q, p.r, p.m], ?_, ?_⟩
      · intro i _
        fin_cases i
        · exact hp.f
        · exact hp.t
        · exact hp.q
        · exact hp.r
        · exact hp.m
      · simp [g, coord]
    · rintro ⟨y, hy, rfl⟩
      have h0 := hy 0 (Set.mem_univ _)
      have h1 := hy 1 (Set.mem_univ _)
      have h2 := hy 2 (Set.mem_univ _)
      have h3 := hy 3 (Set.mem_univ _)
      have h4 := hy 4 (Set.mem_univ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Icc] at h0 h1 h2 h3 h4
      refine ⟨⟨y 0, y 1, y 2, y 3, y 4, 0, 0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl⟩, ?_⟩
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨le_rfl, by norm_num⟩
      · simp [g, coord]
  rw [himg]
  exact hS.image hg

theorem phi_contDiff : ContDiff ℝ 1 phi := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [phi] <;> fun_prop

/-- Lipschitz inverse of `phi` on `ConsBox`. -/
theorem phi_inverse_lipschitz :
    ∃ C : ℝ, ∀ x ∈ ConsBox, ∀ y ∈ ConsBox, ‖x - y‖ ≤ C * ‖phi x - phi y‖ :=
  GHUX.General.exists_inverse_lipschitz consBox_compact
    (fun _ _ => phi_contDiff.hasStrictFDerivAt one_ne_zero)
    (fun x hx => fderiv_phi_inj x hx) phi_injOn

/-- `phi` bounded on `ConsBox`. -/
theorem phi_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ ConsBox, ∀ i, |phi x i| ≤ B := by
  obtain ⟨C, hC⟩ := consBox_compact.exists_bound_of_continuousOn
    (phi_diff.continuous.continuousOn)
  refine ⟨max 1 C, le_max_left _ _, fun x hx i => ?_⟩
  have := (norm_le_pi_norm (phi x) i).trans (hC x hx)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_right _ _)

end GHUX.Spectral.Peso
