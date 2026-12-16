/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ComparacionPlanar
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Incidencia
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Rango y cintura del bipartito de comparación

El grafo que amplía K₃,₃ con k brazos de dos aristas es conexo, tiene 6+k vértices y 9+2k aristas. Su número de Betti es k+4. La alternancia entre clases impide ciclos impares, por lo que su cintura es al menos cuatro.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota de cintura se obtiene por inducción en los recorridos y se usa después para el peso uniforme.

## Main results

* `rank`: Número de Betti del grafo construido
* `girth`: Cintura suficiente para asignar peso un cuarto a todas las aristas
-/

@[expose] public section

namespace Multiplicidad.Planar.Comparison

open SimpleGraph Multiplicidad.Betti
open scoped ENat

variable {k : Nat} {x y : Spot k}

theorem connected (k : Nat) : (graph k).Connected := by
  have thru (x : Spot k) : (graph k).Reachable (.inl (some false)) x := by
    rcases x with (p|i|i)
    · exact (old_edge k (some false) 0).reachable.trans (old_edge k p 0).symm.reachable
    · exact (old_edge k (some false) i).reachable
    · exact (new_edge false i).reachable
  exact ⟨fun x y => (thru x).symm.trans (thru y)⟩

theorem single (k : Nat) :
    Nat.card ((graph k).induce (graph k).support).ConnectedComponent = 1 := by
  rw [support_all]
  have h := (induceUnivIso (graph k)).connected_iff.mpr (connected k)
  let _ := h.preconnected.subsingleton_connectedComponent
  let _ := h.nonempty
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

theorem rank (k : Nat) : betti (graph k) = k+4 := by
  have t : Nat.card (graph k).support = 6+k := by
    rw [support_all,Nat.card_eq_fintype_card]
    simp [Spot,Pole,Wing]
    omega
  rw [betti,edge_card,single,t]
  omega

def part : Spot k → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem switch (h : (graph k).Adj x y) : part x ≠ part y := by
  obtain ⟨a,eq⟩ := edge_mem.mp (show s(x,y) ∈ (graph k).edgeSet from h)
  rcases a with (⟨p,i⟩|⟨p,i⟩) <;>
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [part]

theorem parity (P : (graph k).Walk x y) : P.length%2 = 0 ↔ part x = part y := by
  induction P with
  | nil => simp
  | @cons u v w a Q ih =>
    have ne := switch a
    have d : part u = part w ↔ ¬part v = part w := by
      cases hu : part u <;> cases hv : part v <;> cases hw : part w <;> simp_all
    rw [Walk.length_cons,d,← ih]
    omega

theorem girth (k : Nat) : (↑(4 : Nat) : ℕ∞) ≤ (graph k).egirth := by
  apply le_egirth.mpr
  intro u P hp
  have h := (parity P).mpr rfl
  have g := hp.isCircuit.three_le_length
  exact ENat.natCast_le_natCast.mpr (by omega)

end Multiplicidad.Planar.Comparison
