/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.List.Flatten

/-!
# Transformers: prefix causality of the corrected per-query gate

The per-query spread gate of the corrected reference: common-maximum rescaling with a positive
floor, population variance of each head, head weight clipped to [0,1], output h/(1+eps c). The gate
followed by any per-query projection preserves prefix causality of an upstream causal head-output
map, evaluation by query chunks equals evaluation of the whole sequence, eps = 0 returns the input,
and the factor lies in [1/(1+eps),1]. The numerical checks, the NeoX adapter, the rotary reference
and the loss routine are not formalized.

## Main results

* `TransformersCausalReference.gate_factor_mem`: the gate factor lies in [1/(1+eps),1]
* `TransformersCausalReference.gate_zero`: at eps = 0 the input is returned exactly
* `TransformersCausalReference.prefix_causal`: gate followed by a per-query projection preserves prefix causality
* `TransformersCausalReference.chunk_invariant`: partitioning the queries into chunks does not change the result

## References

* C. Marin, Transformers attend, part I (blueprint transformers-attend-I-full), Proposition prop:causal_reference (prefix causality of the corrected reference).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TransformersCausalReference

open Finset

variable {A R : ℕ}

/-- The common maximum absolute value of all coordinates and heads, raised to a positive floor `δ`. -/
noncomputable def scale (δ : ℝ) (h : Fin A → Fin R → ℝ) : ℝ :=
  max (⨆ p : Fin A × Fin R, |h p.1 p.2|) δ

/-- The rescaled outputs `u = h / scale`. -/
noncomputable def rescaled (δ : ℝ) (h : Fin A → Fin R → ℝ) : Fin A → Fin R → ℝ :=
  fun a r => h a r / scale δ h

/-- Population variance over the coordinates of head `a`. -/
noncomputable def popVar (u : Fin A → Fin R → ℝ) (a : Fin A) : ℝ :=
  (∑ r, (u a r - (∑ s, u a s) / R) ^ 2) / R

/-- The head weight `c a = [1 - v a / max (mean_a v) τ]₀¹`. -/
noncomputable def weight (δ τ : ℝ) (h : Fin A → Fin R → ℝ) (a : Fin A) : ℝ :=
  max 0 (min 1 (1 - popVar (rescaled δ h) a /
    max ((∑ b, popVar (rescaled δ h) b) / A) τ))

/-- The gated head outputs `h' = h / (1 + ε c)`. -/
noncomputable def gate (ε δ τ : ℝ) (h : Fin A → Fin R → ℝ) : Fin A → Fin R → ℝ :=
  fun a r => h a r / (1 + ε * weight δ τ h a)

theorem weight_mem (δ τ : ℝ) (h : Fin A → Fin R → ℝ) (a : Fin A) :
    0 ≤ weight δ τ h a ∧ weight δ τ h a ≤ 1 := by
  unfold weight
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- At `ε = 0` the input is returned exactly. -/
theorem gate_zero (δ τ : ℝ) (h : Fin A → Fin R → ℝ) : gate 0 δ τ h = h := by
  funext a r
  simp [gate]

/-- The factor `1 / (1 + ε c)` lies in `[1/(1+ε), 1]` for `ε ≥ 0`. -/
theorem gate_factor_mem {ε : ℝ} (hε : 0 ≤ ε) (δ τ : ℝ) (h : Fin A → Fin R → ℝ) (a : Fin A) :
    1 / (1 + ε) ≤ 1 / (1 + ε * weight δ τ h a) ∧ 1 / (1 + ε * weight δ τ h a) ≤ 1 := by
  obtain ⟨h0, h1⟩ := weight_mem δ τ h a
  have hc : 0 ≤ ε * weight δ τ h a := mul_nonneg hε h0
  have hcε : ε * weight δ τ h a ≤ ε := by nlinarith
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith

/-- The gate depends on the query's head outputs only: equal inputs give equal outputs. -/
theorem gate_congr (ε δ τ : ℝ) {h h' : Fin A → Fin R → ℝ} (e : h = h') :
    gate ε δ τ h = gate ε δ τ h' := by rw [e]

/-- An upstream map `H` from input sequences to per-position head outputs is prefix causal if the
output at `t` depends only on the input at positions `≤ t`. -/
def PrefixCausal {X Y : Type*} (H : (ℕ → X) → ℕ → Y) : Prop :=
  ∀ (x y : ℕ → X) (t : ℕ), (∀ s ≤ t, x s = y s) → H x t = H y t

/-- The displayed gate followed by a per-query output projection `P` preserves prefix causality. -/
theorem prefix_causal {X Z : Type*} (ε δ τ : ℝ)
    (H : (ℕ → X) → ℕ → (Fin A → Fin R → ℝ)) (hH : PrefixCausal H)
    (P : (Fin A → Fin R → ℝ) → Z) :
    PrefixCausal (fun x t => P (gate ε δ τ (H x t))) := by
  intro x y t hxy
  simp only
  rw [hH x y t hxy]

/-- Evaluating the per-query rule chunk by chunk and concatenating equals evaluating the
concatenation of the chunks: partitioning the queries does not change the result. -/
theorem chunk_invariant {Z : Type*} (ε δ τ : ℝ) (H : ℕ → (Fin A → Fin R → ℝ))
    (P : (Fin A → Fin R → ℝ) → Z) (chunks : List (List ℕ)) :
    (chunks.map fun c => c.map fun t => P (gate ε δ τ (H t))).flatten
      = chunks.flatten.map fun t => P (gate ε δ τ (H t)) := by
  rw [List.map_flatten]

end TransformersCausalReference
