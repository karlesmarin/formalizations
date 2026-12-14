/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoNewtonR
public import Formalizations.Physics.GHUX.PesoMin1
public import Formalizations.Physics.GHUX.PesoInjPos

/-!
# `th:peso` (2), determination with insertions (GHU X, T8)

Case `S = f(α+β) = 0`: both insertions are zero and it reduces to the conservative case
(`th_peso_1_inj_proof`). Case `S > 0`: `peso2_inj_pos` (`PesoInjPos`). This module completes the
determination of claim 2.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (Za sqSum powerSum Conservative SameCoord SameCoordIns)

/-- The first power sum is `S = f (α + β)` (trace of the physical matrix). -/
theorem powerSum_one (p : Parameters) : powerSum p 1 = p.f * (p.a + p.b) := by
  have h := newton_re p 0 (by norm_num)
  simp [Parameters.data, Parameters.raw, Parameters.center, Parameters.s] at h
  linarith

/-- `th:peso`, claim 2, determination. -/
theorem th_peso_2_inj_proof (p q : Parameters) (hp : Box p) (hq : Box q) (hZ : p.Za = q.Za)
    (hS : ∀ k ∈ Finset.Icc 1 9, powerSum p k = powerSum q k) : SameCoordIns p q := by
  have h1 := hS 1 (by simp)
  rw [powerSum_one, powerSum_one] at h1
  have hpa := hp.a.1
  have hpb := hp.b.1
  have hqa := hq.a.1
  have hqb := hq.b.1
  have hpf := hp.f.1
  have hqf := hq.f.1
  rcases eq_or_lt_of_le (add_nonneg hpa hpb) with h0 | hpos
  · -- p.a + p.b = 0
    have hpa0 : p.a = 0 := by linarith
    have hpb0 : p.b = 0 := by linarith
    have hq0 : q.f * (q.a + q.b) = 0 := by rw [← h1, ← h0]; ring
    have hqs : q.a + q.b = 0 := by
      rcases mul_eq_zero.mp hq0 with h | h
      · linarith
      · exact h
    have hqa0 : q.a = 0 := by linarith
    have hqb0 : q.b = 0 := by linarith
    have hS' : ∀ k ∈ Finset.Icc 1 4, sqSum p k = sqSum q k := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have := hS (2 * k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [sqSum, this]
    have hc := th_peso_1_inj_proof p q hp hq ⟨hpa0, hpb0⟩ ⟨hqa0, hqb0⟩ hZ hS'
    exact ⟨hc, by rw [hpa0, hqa0], by rw [hpb0, hqb0]⟩
  · exact peso2_inj_pos p q hp hq hZ hS hpos

end GHUX.Spectral.Peso
