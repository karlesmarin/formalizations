/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralParameters
public import Formalizations.Physics.GHUX.PesoMargins

/-!
# From the box `Box` to the numerical hypotheses of the margins (GHU X, T8)

The pointwise inequalities used by the appendix (`paper/cotasactivas.tex`, lines 87-90):
`4.16 ≤ A ≤ 5.44`, `0.04 ≤ r² ≤ 0.25`, `0 ≤ m² ≤ 0.0016`, `0.01 ≤ q² ≤ 0.16`,
`q ≤ 2r`, `r ≤ 5q`, and `c = 5A + r² + m² ∈ [20.84, 27.4516]`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters

variable {p : Parameters}

theorem box_A (hp : Box p) : (4.16:ℝ) ≤ p.A ∧ p.A ≤ 5.44 := by
  obtain ⟨h1, h2⟩ := hp.t
  simp only [A, h]
  constructor <;> nlinarith

theorem box_R (hp : Box p) : (0.04:ℝ) ≤ p.R ∧ p.R ≤ 0.25 := by
  obtain ⟨h1, h2⟩ := hp.r
  simp only [R]
  constructor <;> nlinarith

theorem box_N (hp : Box p) : 0 ≤ p.N ∧ p.N ≤ 0.0016 := by
  obtain ⟨h1, h2⟩ := hp.m
  simp only [N]
  constructor <;> nlinarith

theorem box_Q (hp : Box p) : (0.01:ℝ) ≤ p.Q ∧ p.Q ≤ 0.16 := by
  obtain ⟨h1, h2⟩ := hp.q
  simp only [Q]
  constructor <;> nlinarith

theorem box_ratio (hp : Box p) : p.q ≤ 2 * p.r ∧ p.r ≤ 5 * p.q := by
  obtain ⟨h1, h2⟩ := hp.q
  obtain ⟨h3, h4⟩ := hp.r
  constructor <;> linarith

/-- `c = 5A + r² + m² ∈ [20.84, 27.4516]` (cotasactivas.tex, line 87). -/
theorem box_trace (hp : Box p) : (20.84:ℝ) ≤ 5 * p.A + p.R + p.N ∧
    5 * p.A + p.R + p.N ≤ 27.4516 := by
  have := box_A hp
  have := box_R hp
  have := box_N hp
  constructor <;> linarith

end Parameters
end GHUX.Spectral
