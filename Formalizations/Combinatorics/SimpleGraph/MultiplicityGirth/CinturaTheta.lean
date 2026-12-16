/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DosBrazosTheta
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CarasTheta

/-!
# Agudeza entera de la theta en cada cintura par

Para cualquier b≥1 y d natural, la theta de b+1 brazos con d+2 aristas por brazo tiene cintura exactamente 2(d+2), rango b y satisface la igualdad de la cota entera plana. Esto realiza cada cintura par desde cuatro en un grafo simple explícito.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota inferior de cintura se verifica en todos los subconjuntos pares no vacíos y el circuito de dos brazos vecinos aporta la cota superior.

## Main results

* `girth`: Cintura exacta de la theta
* `exact_even`: Igualdad entera con rango, cintura y número de aristas del grafo concreto
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph Multiplicidad.Paridad Multiplicidad.Betti
open scoped ENat Classical

variable {b d j : Nat}

theorem girth_lower (b d : Nat) : (↑(2*(d+2) : Nat) : ℕ∞) ≤ (net b d).egirth := by
  apply (girth_iff _ _).mpr
  intro T sub even nz
  obtain ⟨i,a,ne,h⟩ := pair_inside sub even nz
  have t := Finset.card_le_card h
  rwa [List.toFinset_card_of_nodup (circuit d ne).isTrail.edges_nodup,
    Walk.length_edges,rim_length] at t

theorem girth (d : Nat) (hb : 1 ≤ b) : (net b d).egirth = ↑(2*(d+2) : Nat) := by
  apply le_antisymm _ (girth_lower b d)
  have h := (circuit d (next_distinct hb 0)).egirth_le_length
  rwa [rim_length] at h

theorem exact_even (d : Nat) (hb : 1 ≤ b) :
    betti (net b d) = b ∧ (net b d).egirth = ↑(2*(d+2) : Nat) ∧
      2 * Nat.card (net b d).edgeSet = (b+1)*(2*(d+2)) := by
  refine ⟨rank b d,girth d hb,?_⟩
  rw [edge_count]
  exact Nat.mul_left_comm 2 (b+1) (d+2)

end Multiplicidad.Planar.Theta
