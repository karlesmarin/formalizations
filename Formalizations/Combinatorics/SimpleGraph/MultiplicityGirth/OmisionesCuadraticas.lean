/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AcordesCamino
public import Mathlib.Tactic.Ring

/-!
# Primera cota de dispersión para las aristas variables

Si un grafo simple de orden a lo sumo g² y cintura al menos g posee
una familia no vacía de hasta dieciocho caminos hamiltonianos entre dos
extremos fijos, cada fila omite tantos lados del ambiente como acordes
tiene el camino. El recuento de omisiones da m² ≤ 700²g³ para g ≥ 72.
Se permiten filas repetidas y aristas ambientales no usadas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer uso de la dispersión en el argumento del Teorema 9 sin apelar al resultado asintótico externo.

## Main results

* `variable_square`: Cota para el cuadrado del número de aristas variables.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open scoped ENat Classical

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
variable {G : SimpleGraph V} {u v : V} {g : Nat}

theorem variable_square (p : ι → G.Walk u v) (hp : ∀ i, (p i).IsHamiltonian)
    (i : ι) (few : Fintype.card ι ≤ 18) (hg : (g : ℕ∞) ≤ G.egirth)
    (lg : 72 ≤ g) (quad : Nat.card V ≤ g^2) :
    (Nat.card (variableGraph (fun j => (p j).edges.toFinset)).edgeSet)^2 ≤ 700^2*g^3 := by
  let S := fun j => (p j).edges.toFinset
  have inside : ∀ j e, e ∈ S j → e ∈ G.edgeSet :=
    fun j _ h => (p j).edges_subset_edgeSet (List.mem_toFinset.mp h)
  have size (j : ι) : (S j).card = Fintype.card V - 1 := by
    unfold S
    rw [List.toFinset_card_of_nodup (hp j).isPath.isTrail.edges_nodup,
      Walk.length_edges,(hp j).length_eq]
  have bound := missing S inside (S i).card (fun j => (size j).trans (size i).symm)
  have chords := chords_quadratic (hp i) hg lg quad
  have both := bound.trans (Nat.mul_le_mul_right _ few)
  refine (Nat.pow_le_pow_left both 2).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left (18^2) chords).trans ?_
  calc
    _ = (18^2*(2*9^3))*g^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Multiplicidad.Dispersion
