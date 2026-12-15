/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Relay floors: reciprocity of the no-jump propagator of a piecewise constant pulse

For a piecewise constant pulse with segments (t_k, H_k) and diagonal loss Gamma, the no-jump
propagator is the time-ordered product of exp(-i t_k (H_k - (i/2) Gamma)). The time-reversed
transposed pulse (reverse order, each H_k transposed) has as propagator the transpose of the
original one, so <A|U_rev|B> = <B|U|A> and the transfer populations coincide. The Lindblad part with
dephasing, the coherence through the coherence lemma, admissibility and non piecewise constant
pulses are not formalized.

## Main results

* `RelayReciprocity.prop_revT`: the propagator of the reversed transposed pulse is the transpose
* `RelayReciprocity.entry_reciprocity`: <A|U_rev|B> = <B|U|A>
* `RelayReciprocity.population_reciprocity`: the population A to B under the pulse equals the population B to A under the time-reversed pulse

## References

* C. Marin, Relay floors (blueprint relay-floors), Proposition prop:reciprocity (Reciprocity), the no-jump propagator step.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RelayReciprocity

open Matrix NormedSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The no-jump propagator of one segment of duration `t` and Hamiltonian `H` with diagonal loss
`Γ`: `exp (-i t (H - (i/2) Γ))`. -/
noncomputable def seg (Γ : Matrix n n ℂ) (s : ℝ × Matrix n n ℂ) : Matrix n n ℂ :=
  exp ((-Complex.I * (s.1 : ℂ)) • (s.2 - (Complex.I / 2) • Γ))

/-- The propagator of a piecewise constant pulse given in time order: the earliest segment acts first. -/
noncomputable def prop (Γ : Matrix n n ℂ) : List (ℝ × Matrix n n ℂ) → Matrix n n ℂ
  | [] => 1
  | s :: l => prop Γ l * seg Γ s

/-- The time-reversed and transposed pulse: the segments in reverse order, each `H` transposed. -/
def revT (l : List (ℝ × Matrix n n ℂ)) : List (ℝ × Matrix n n ℂ) :=
  l.reverse.map fun s => (s.1, s.2ᵀ)

theorem prop_append (Γ : Matrix n n ℂ) (l₁ l₂ : List (ℝ × Matrix n n ℂ)) :
    prop Γ (l₁ ++ l₂) = prop Γ l₂ * prop Γ l₁ := by
  induction l₁ with
  | nil => simp [prop]
  | cons s l ih => simp [prop, ih, Matrix.mul_assoc]

/-- The segment propagator of the transposed Hamiltonian is the transpose, for `Γ` diagonal
(symmetric). -/
theorem seg_transpose {Γ : Matrix n n ℂ} (hΓ : Γᵀ = Γ) (s : ℝ × Matrix n n ℂ) :
    seg Γ (s.1, s.2ᵀ) = (seg Γ s)ᵀ := by
  unfold seg
  rw [← Matrix.exp_transpose]
  congr 1
  simp [Matrix.transpose_smul, Matrix.transpose_sub, hΓ]

/-- The propagator of the reversed transposed pulse is the transpose of the propagator. -/
theorem prop_revT {Γ : Matrix n n ℂ} (hΓ : Γᵀ = Γ) (l : List (ℝ × Matrix n n ℂ)) :
    prop Γ (revT l) = (prop Γ l)ᵀ := by
  induction l with
  | nil => simp [revT, prop]
  | cons s l ih =>
    have e : revT (s :: l) = revT l ++ [(s.1, s.2ᵀ)] := by simp [revT]
    rw [e, prop_append, ih]
    simp [prop, seg_transpose hΓ, Matrix.transpose_mul]

/-- `⟨A|U_rev|B⟩ = ⟨B|U|A⟩`. -/
theorem entry_reciprocity {Γ : Matrix n n ℂ} (hΓ : Γᵀ = Γ) (l : List (ℝ × Matrix n n ℂ))
    (A B : n) : prop Γ (revT l) A B = prop Γ l B A := by
  rw [prop_revT hΓ]
  rfl

/-- The transfer population from `A` to `B` in the no-jump block equals that from `B` to `A` of the
reversed transposed pulse. -/
theorem population_reciprocity {Γ : Matrix n n ℂ} (hΓ : Γᵀ = Γ) (l : List (ℝ × Matrix n n ℂ))
    (A B : n) : ‖prop Γ l B A‖ ^ 2 = ‖prop Γ (revT l) A B‖ ^ 2 := by
  rw [entry_reciprocity hΓ]

end RelayReciprocity
