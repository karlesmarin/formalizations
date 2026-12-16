/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Option

/-!
# El grafo de comparación de K₃,₃ con brazos adicionales

Se construye en grafos simples el bipartito completo de dos clases de tamaño tres y se añaden k brazos de dos aristas entre dos vértices de la primera clase. Cada brazo tiene un vértice interior propio. El grafo conserva las nueve aristas iniciales y añade exactamente dos por brazo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La segunda clase se amplía con los k puntos interiores. El tercer vértice de la primera clase conserva solo sus tres enlaces originales.

## Main results

* `bar_inj`: Índices de arista sin repeticiones
* `edge_card`: Las 9+2k aristas del grafo de comparación
* `support_all`: Ausencia de vértices aislados
-/

@[expose] public section

namespace Multiplicidad.Planar.Comparison

open SimpleGraph

abbrev Pole := Option Bool
abbrev Wing (k : Nat) := Fin 3 ⊕ Fin k
abbrev Spot (k : Nat) := Pole ⊕ Wing k
abbrev Tie (k : Nat) := (Pole × Fin 3) ⊕ (Bool × Fin k)

variable {k : Nat}

def bar : Tie k → Sym2 (Spot k)
  | .inl (p,i) => s(.inl p,.inr (.inl i))
  | .inr (p,i) => s(.inl (some p),.inr (.inr i))

def graph (k : Nat) : SimpleGraph (Spot k) :=
  fromEdgeSet (Set.range bar)

theorem bar_inj (k : Nat) : Function.Injective (bar (k := k)) := by
  intro x y h
  rcases x with (⟨p,i⟩|⟨p,i⟩) <;> rcases y with (⟨q,j⟩|⟨q,j⟩) <;>
    simp [bar] at h ⊢ <;> exact h

theorem edge_mem {e : Sym2 (Spot k)} : e ∈ (graph k).edgeSet ↔ ∃ x : Tie k, bar x = e := by
  rw [graph,edgeSet_fromEdgeSet]
  constructor
  · exact fun h => h.1
  · rintro ⟨x,rfl⟩
    refine ⟨⟨x,rfl⟩,?_⟩
    rcases x with (⟨p,i⟩|⟨p,i⟩) <;> simp [bar]

theorem edge_card (k : Nat) : Nat.card (graph k).edgeSet = 9+2*k := by
  let f (x : Tie k) : (graph k).edgeSet := ⟨bar x,edge_mem.mpr ⟨x,rfl⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => bar_inj k (congrArg Subtype.val h),?_⟩
    rintro ⟨e,he⟩
    obtain ⟨x,rfl⟩ := edge_mem.mp he
    exact ⟨x,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_eq_fintype_card]
  simp [Tie,Pole]

theorem old_edge (k : Nat) (p : Pole) (i : Fin 3) :
    (graph k).Adj (.inl p) (.inr (.inl i)) :=
  edge_mem.mpr ⟨.inl (p,i),rfl⟩

theorem new_edge (p : Bool) (i : Fin k) :
    (graph k).Adj (.inl (some p)) (.inr (.inr i)) :=
  edge_mem.mpr ⟨.inr (p,i),rfl⟩

theorem support_all (k : Nat) : (graph k).support = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (p|i|i)
  · exact (old_edge k p 0).mem_support_left
  · exact (old_edge k none i).mem_support_right
  · exact (new_edge false i).mem_support_right

end Multiplicidad.Planar.Comparison
