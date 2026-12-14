/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasWindow

/-!
# Dilation of a design of readings (GHU X, T12, `th:muestras`)

Dilation `s ↦ L s` of a design of `n` windows: its windows become `(L S₀, ∞)`. It is separated
from `MuestrasWindow` so that the inventory, which indexes by short name within each file, does
not confuse `Window.dilate` with `Design.dilate`. The declaration is the same one that was in
`MuestrasWindow`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

namespace Design

/-- Dilation of a design: its windows become `(L S₀, ∞)`. -/
noncomputable def dilate {n : ℕ} {S₀ : ℝ} (L : ℝ) (hL : 0 < L) (D : Design n S₀) : Design n (L * S₀) where
  win i := (D.win i).dilate L hL
  above i := mul_lt_mul_of_pos_left (D.above i) hL
  disjoint i j h := mul_lt_mul_of_pos_left (D.disjoint i j h) hL

end Design

end GHUX.Muestras
