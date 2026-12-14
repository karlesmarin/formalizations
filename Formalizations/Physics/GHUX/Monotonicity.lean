/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Limit and average of the filter

Proves that the response tends to one and that its average grows strictly. The measure is positive
and nonzero. Integrability is required for each coupling and positive transfers almost
everywhere.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Channel

open MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] (c : GHUX.Channel ι)

theorem response_tendsto_one {s : ℝ} (hs : 0 < s) :
    Tendsto (c.response s) atTop (𝓝 1) := by
  have hlin : Tendsto (fun y : ℝ => 1 + y * c.u s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (c.u_pos hs))
  have htop : Tendsto (fun y : ℝ => 1 / (1 + y * c.u s)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlin
  have h : Tendsto (fun y => 1 - c.response s y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      ((eventually_ge_atTop 0).mono fun _ hy => (c.response_bounds hs hy).2.1.le)
      ((eventually_ge_atTop 0).mono fun _ hy => (c.response_bounds hs hy).2.2)
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- A nonzero positive measure need not be a probability measure. -/
theorem integral_strictMono {μ : Measure ℝ} (hμ : μ ≠ 0) (hs : ∀ᵐ s ∂μ, 0 < s)
    (hint : ∀ y, 0 ≤ y → Integrable (fun s => c.response s y) μ) :
    StrictMonoOn (fun y => ∫ s, c.response s y ∂μ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have h : ∀ᵐ s ∂μ, c.response s x < c.response s y :=
    hs.mono fun _ hpos => c.response_strictMono hpos hx hy hxy
  have hle : (fun s => c.response s x) ≤ᵐ[μ] (fun s => c.response s y) :=
    h.mono fun _ hlt => hlt.le
  refine lt_of_le_of_ne (integral_mono_ae (hint x hx) (hint y hy) hle) ?_
  intro e
  have he := (integral_eq_iff_of_ae_le (hint x hx) (hint y hy) hle).mp e
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨s, hsx, hsy⟩ := (h.and he).exists
  exact hsx.ne hsy

end GHUX.Channel
