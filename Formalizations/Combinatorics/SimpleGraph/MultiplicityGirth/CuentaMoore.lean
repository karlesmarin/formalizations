/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ChoquesMoore

/-!
# Recuento exacto en ramas cortas de un grafo de cintura grande

La recurrencia de las extensiones sin retroceso, sumada desde
profundidad cero hasta k, da exactamente el número de vértices de
cada rama si 2k<g. Con un vértice o una arista como centro se obtienen
las dos cotas superiores de los recuentos en términos del orden. No
se necesita cota inferior de grado para esta parte del argumento.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Tamaños de árboles de Moore en las profundidades determinadas por la paridad de g.

## Main results

* `branch_count`: La recurrencia sin retroceso cuenta extremos distintos.
* `vertex_upper`: Cota alrededor de un vértice.
* `edge_upper`: Cota alrededor de una arista.
-/

@[expose] public section

namespace Multiplicidad.Moore

open SimpleGraph
open scoped ENat

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {g k : Nat} {u v : V}

def count (G : SimpleGraph V) [DecidableRel G.Adj] : Nat → V → V → Nat
  | 0, _, _ => 1
  | k+1, u, v => 1 + ∑ w ∈ (G.neighborFinset v).erase u, count G k v w

theorem fan_count (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*(k+1) < g)
    {s : Finset V} (hs : s ⊆ G.neighborFinset u) :
    (insert u (s.biUnion (branch G k u))).card =
      1 + ∑ v ∈ s, (branch G k u v).card := by
  have adj (v) (hv : v ∈ s) := (G.mem_neighborFinset u v).mp (hs hv)
  have miss : u ∉ s.biUnion (branch G k u) := by
    intro h
    obtain ⟨v,hv,hit⟩ := Finset.mem_biUnion.mp h
    exact no_return gir (adj v hv) (by omega) hit
  rw [Finset.card_insert_of_notMem miss,Finset.card_biUnion,Nat.add_comm]
  exact fun v hv w hw ne => disjoint_spokes gir (adj v hv) (adj w hw) ne small

theorem branch_count (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*k < g) (u v : V) :
    (branch G k u v).card = count G k u v := by
  induction k generalizing u v with
  | zero => simp [branch,count]
  | succ k ih =>
    rw [branch,count,fan_count gir small (Finset.erase_subset _ _)]
    congr 1
    exact Finset.sum_congr rfl (fun w _ => ih (by omega) v w)

theorem vertex_upper (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*(k+1) < g) (u : V) :
    1 + (∑ v ∈ G.neighborFinset u, count G k u v) ≤ Fintype.card V := by
  have b := Finset.card_le_univ (insert u ((G.neighborFinset u).biUnion (branch G k u)))
  rw [fan_count gir small (Finset.Subset.refl _)] at b
  simp_rw [branch_count gir (show 2*k < g by omega)] at b
  exact b

theorem edge_upper (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*k+1 < g) (e : G.Adj u v) :
    count G k u v + count G k v u ≤ Fintype.card V := by
  have b := Finset.card_le_univ (branch G k u v ∪ branch G k v u)
  rw [Finset.card_union_of_disjoint (disjoint_halves gir e small)] at b
  simp_rw [branch_count gir (show 2*k < g by omega)] at b
  exact b

end Multiplicidad.Moore
