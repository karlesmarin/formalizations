/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DiferenciasPareja

/-!
# Obstrucción de dos aristas variables en una misma fila

En una fila hamiltoniana, un conjunto par no vacío de aristas ha de ser la fila completa. Por tanto, si un conjunto de este tipo solo usa aristas comunes y dos variables del mismo color, habrá a lo sumo dos aristas exclusivas de esa fila. Se cuantifica para la pareja de caminos o ciclos en un grafo simple finito.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La contradicción requiere r mayor que dos y no usa una cota de cintura.

## Main results

* `Full.two_possible`: Cota de aristas exclusivas cuando hay un subconjunto par soportado por dos
* `Duo.forbid`: Exclusión del subconjunto par monocromático
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Paridad
open scoped symmDiff

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : Nat}
variable {A B U : Finset (Sym2 V)} {e f : Sym2 V}

theorem Full.two_possible (h : Full G p A) (in_e : e ∈ A) (in_f : f ∈ A)
    (tiny : U ⊆ {e,f} ∪ (A ∩ B)) (even : EvenEdges U) (nz : U.Nonempty) :
    (A \ B).card ≤ 2 := by
  have sub : U ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp (tiny hx) with a|a
    · rcases Finset.mem_insert.mp a with c|c
      · exact c ▸ in_e
      · exact (Finset.mem_singleton.mp c) ▸ in_f
    · exact (Finset.mem_inter.mp a).1
  rw [h.whole sub even nz] at tiny
  have cover : A \ B ⊆ {e,f} := by
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (tiny l)).resolve_right fun b => r (Finset.mem_inter.mp b).2
  have card : ({e,f} : Finset (Sym2 V)).card ≤ 2 := by
    by_cases q : e=f <;> simp [q]
  exact (Finset.card_le_card cover).trans card

variable [Fintype V] (D : Duo G p)

theorem Duo.forbid (big : 2 < D.r) (he : e ∈ D.delta) (hf : f ∈ D.delta)
    (same : f ∈ D.left ↔ e ∈ D.left)
    (tiny : U ⊆ {e,f} ∪ (D.left ∩ D.right)) (even : EvenEdges U) (nz : U.Nonempty) :
    False := by
  by_cases a : e ∈ D.left
  · exact (not_le_of_gt big) (D.blue.two_possible a (same.mpr a) tiny even nz)
  · have b : f ∉ D.left := fun h => a (same.mp h)
    have er := ((Finset.mem_symmDiff.mp he).resolve_left fun h => a h.1).1
    have fr := ((Finset.mem_symmDiff.mp hf).resolve_left fun h => b h.1).1
    rw [Finset.inter_comm] at tiny
    have low := D.red.two_possible er fr tiny even nz
    rw [D.balanced] at low
    exact (not_le_of_gt big) low

end Multiplicidad.Pareja
