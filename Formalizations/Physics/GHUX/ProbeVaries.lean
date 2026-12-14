/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Variation of observables with respect to a cost

The bound of the value and the bound of its variation are separated. The cost does not have to
satisfy a triangle inequality. In particular it may already include the division by the square of
the smaller of the two active couplings.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
variable {T : Type}

structure Cost (T : Type) where
  d : T → T → ℝ
  pos : ∀ p q, 0 ≤ d p q
  sym : ∀ p q, d p q = d q p

def diff (f : T → ℝ) (p q : T) := |f p - f q|
def Varies (c : Cost T) (E : T → T → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ p q, E p q ≤ K * c.d p q
def Small (f : T → ℝ) := ∃ K : ℝ, 0 ≤ K ∧ ∀ p, |f p| ≤ K

structure Known (c : Cost T) (f : T → ℝ) : Prop where
  bound : Small f
  change : Varies c (diff f)

variable {c : Cost T} {F G : T → T → ℝ} {a b : T → ℝ}

namespace Varies

theorem mono (h : Varies c F) (e : ∀ p q, G p q ≤ F p q) : Varies c G := by
  obtain ⟨K,hK,hs⟩ := h
  exact ⟨K,hK,fun p q => (e p q).trans (hs _ _)⟩

theorem add (h : Varies c F) (g : Varies c G) :
    Varies c (fun p q => F p q + G p q) := by
  obtain ⟨K,hK,hs⟩ := h
  obtain ⟨L,hL,ls⟩ := g
  exact ⟨K+L,add_nonneg hK hL,fun p q => by
    rw [add_mul]; exact add_le_add (hs p q) (ls p q)⟩

theorem scale (h : Varies c F) (s : ℝ) (hs : 0 ≤ s) :
    Varies c (fun p q => s * F p q) := by
  obtain ⟨K,hK,hb⟩ := h
  exact ⟨s*K,mul_nonneg hs hK,fun p q => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb p q) hs⟩

end Varies

end
end GHUX.Probe
