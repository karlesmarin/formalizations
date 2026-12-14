/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.CondicionPerturb

/-!
# Ordered masses and coefficients (GHU X, T7)

Definitions `coords` and `massVec` (those of `CondicionStatement`) and `masses_perturb`:
uniformly on the box, if the thirteen coefficients `data k` of two parameters differ by less than
`ε ≤ ε₁`, the max norms of the mass vectors differ by less than `K ε`. It is `levels_perturb`
plus `masses i = orient i · (f · levels (massIndex i))`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

/-- Coordinates `(f, t, q, r, m², α, β)`. -/
def coords (p : Parameters) : Fin 7 → ℝ := ![p.f, p.t, p.q, p.r, p.m ^ 2, p.a, p.b]

/-- Vector of the thirteen ordered masses in GeV (`Parameters.masses`). -/
def massVec (p : Parameters) : Fin 13 → ℝ := p.masses

theorem masses_eq_orient (p : Parameters) (i : Fin 13) :
    p.masses i = orient i * (p.f * p.levels (massIndex i)) := by
  have h := signed_mass p i
  have h2 := orient_sq i
  calc p.masses i = (orient i * orient i) * p.masses i := by rw [h2, one_mul]
    _ = orient i * (orient i * p.masses i) := by ring
    _ = _ := by rw [h]

theorem abs_orient (i : Fin 13) : |orient i| = 1 := by
  simp [orient]; split_ifs <;> simp

theorem masses_perturb :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ K : ℝ, 0 < K ∧ ∀ p q : Parameters, Box p → Box q → ∀ ε : ℝ, 0 ≤ ε →
      ε ≤ ε₁ → (∀ k ≤ 13, |q.data k - p.data k| ≤ ε) →
        ‖massVec q - massVec p‖ ≤ K * ε := by
  obtain ⟨ε₁, h1, K, hK, H⟩ := levels_perturb
  refine ⟨ε₁, h1, K, hK, fun p q hp hq ε hε0 hε1 hd => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have := H p q hp hq ε hε0 hε1 hd (massIndex i)
  simp only [Pi.sub_apply, massVec, Real.norm_eq_abs]
  rw [masses_eq_orient, masses_eq_orient, ← mul_sub, abs_mul, abs_orient, one_mul]
  exact this

end

end GHUX.Condicion
