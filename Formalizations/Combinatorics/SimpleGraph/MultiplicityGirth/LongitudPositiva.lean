/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudesSimples
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaTheta
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Existencia y cotas elementales de la longitud mínima de un código gráfico

Para cualquier rango b≥1, la theta subdividida proporciona un grafo simple de rango b y cintura al menos d. Se obtiene un mínimo alcanzado de aristas entre todos esos grafos. Si d≥3, la longitud mínima está entre d y (b+1)⌈d/2⌉.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota superior es la del testigo plano y no presupone que sea óptimo entre todos los grafos. El mínimo se toma en el conjunto de órdenes de aristas de LongitudesSimples.

## Main results

* `length_minimum`: Existencia del mínimo para todos los rangos positivos
* `length_lower`: Toda longitud admisible en rango positivo cubre la distancia
* `elementary_bounds`: Cotas inferior y superior obtenidas con un testigo para cada distancia
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open SimpleGraph Multiplicidad.Planar
open scoped ENat Classical

variable {b d m : Nat}

theorem theta_member (hb : 0 < b) (d k : Nat) (lo : d ≤ 2*(k+2)) :
    (b+1)*(k+2) ∈ Lengths b d := by
  refine ⟨Theta.Node b k,inferInstance,Theta.net b k,Theta.rank b k,?_,Theta.edge_count b k⟩
  rw [Theta.girth k hb]
  exact ENat.natCast_le_natCast.mpr lo

theorem lengths_nonempty (hb : 0 < b) (d : Nat) : (Lengths b d).Nonempty :=
  ⟨_,theta_member hb d d (by omega)⟩

theorem length_minimum (hb : 0 < b) (d : Nat) : IsLeast (Lengths b d) (L b d) :=
  ⟨Nat.sInf_mem (lengths_nonempty hb d),fun _ h => Nat.sInf_le h⟩

theorem length_lower (hb : 0 < b) (h : m ∈ Lengths b d) : d ≤ m := by
  obtain ⟨V,fin,H,conn,size,gir,edge⟩ := connected_size hb h
  by_contra! less
  have tree : H.IsTree := by
    refine ⟨conn,?_⟩
    intro x P hp
    have low := ENat.natCast_le_natCast.mp (le_egirth.mp gir x P hp)
    have sub : P.edges.toFinset ⊆ H.edgeFinset := fun e he =>
      mem_edgeFinset.mpr (P.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have high := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,Walk.length_edges,
      edgeFinset_card,← Nat.card_eq_fintype_card,edge] at high
    omega
  have := (isTree_iff_connected_and_card.mp tree).2
  omega

theorem elementary_bounds (hb : 0 < b) (hd : 3 ≤ d) :
    d ≤ L b d ∧ L b d ≤ (b+1)*((d+1)/2) := by
  have h := length_minimum hb d
  refine ⟨length_lower hb h.1,h.2 ?_⟩
  have x := theta_member hb d ((d+1)/2-2) (by omega)
  rwa [Nat.sub_add_cancel (show 2 ≤ (d+1)/2 by omega)] at x

end Multiplicidad.Longitudes
