/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ContraerCero
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PreciosGrafo

/-!
# Bosque de aristas nulas y eliminación completa de pesos cero

En un grafo simple con pesos reales admisibles para un umbral positivo, las aristas de peso cero forman un bosque. Para el modelo de multigrafo de pesos enteros se itera la contracción de una arista nula, que disminuye estrictamente el número de aristas. Al final todos los pesos son positivos sin alterar rango, cota de distancia ni coste.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La aciclicidad se demuestra en SimpleGraph. En el modelo etiquetado la ausencia de lazos nulos se vuelve a deducir en cada paso, incluso si al contraer aparecen paralelas.

## Main results

* `zero_forest`: Las aristas de peso cero no contienen ningún ciclo
* `rest_smaller`: La contracción quita exactamente una arista
* `positive_form`: Realización con todos los pesos positivos
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open scoped Classical
noncomputable section

variable {V E : Type}

def zeroGraph (H : SimpleGraph V) (w : Sym2 V → ℝ) :=
  SimpleGraph.fromEdgeSet {e | e ∈ H.edgeSet ∧ w e = 0}

theorem zero_forest [DecidableEq V] {H : SimpleGraph V} {w : Sym2 V → ℝ} {t : ℝ}
    (ht : 0 < t) (h : Planar.Feasible H t w) : (zeroGraph H w).IsAcyclic := by
  have sub : zeroGraph H w ≤ H := fun _ _ a => a.1.1
  intro u P hp
  have low := h.2 u (P.mapLe sub) (hp.mapLe sub)
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at low
  have zero : (∑ e ∈ P.edges.toFinset, w e) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have m := P.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [zeroGraph,SimpleGraph.edgeSet_fromEdgeSet] at m
    exact m.1.2
  exact ht.not_ge (low.trans_eq zero)

variable [Fintype E] {G : Multi V E} {w : E → Nat} {b d m : Nat}

theorem rest_smaller (e : E) : Nat.card (Rest e) + 1 = Nat.card E := by
  have eq := Nat.card_congr (Equiv.optionSubtypeNe e)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_option,Rest] using eq

omit [Fintype E] in
theorem positive_form {A : Type} [Fintype A] {M : Multi V A} {x : A → Nat}
    (hd : 0 < d) (state : Realizes M b d m x) :
    ∃ (F : Type) (_ : Fintype F) (J : Multi V F) (y : F → Nat),
      Realizes J b d m y ∧ ∀ e, 0 < y e := by
  by_cases pos : ∀ e, 0 < x e
  · exact ⟨A,inferInstance,M,x,state,pos⟩
  push Not at pos
  obtain ⟨e,he⟩ := pos
  exact positive_form hd (contract_state hd state (Nat.eq_zero_of_le_zero he))
termination_by Nat.card A
decreasing_by exact (rest_smaller e).le

end

end Multiplicidad.Subdivision
