/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PuntosArista

/-!
# Dos direcciones sobre el ciclo de una arista

Si ninguna arista de H es un puente, toda arista orientada inicia un
ciclo simple. Se obtienen así ciclos de longitud al menos g desde cada
vértice del soporte y desde cada arista orientada de H. Dos posiciones
iguales recorridas en sentidos opuestos por un sendero cerrado deben
sumar su longitud total. Esto prueba la disjunción de las direcciones
para los radios utilizados, sin conexión entre componentes distintas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Sustitución de extensiones sin retroceso por subarcos de un ciclo incidente en cada dirección de partida.

## Main results

* `cycle_at_dart`: Ciclo de longitud al menos g que comienza por la arista indicada.
* `cycle_at_vertex`: Ciclo de longitud al menos g en todo vértice del soporte.
* `ray_unique`: Unicidad de la posición y el sentido por debajo de una vuelta.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph
open scoped ENat

variable {V : Type} {H : SimpleGraph V} {x : V} {g n m r : Nat}

def Bridgeless (H : SimpleGraph V) : Prop := ∀ e ∈ H.edgeSet, ¬ H.IsBridge e

theorem cycle_at_dart (freeEdges : Bridgeless H) (hg : (g : ℕ∞) ≤ H.egirth)
    (d : H.Dart) :
    ∃ p : H.Walk d.fst d.fst, p.IsCycle ∧ g ≤ p.length ∧ p.getVert 1 = d.snd := by
  classical
  have nb : ¬ H.IsBridge s(d.snd,d.fst) := freeEdges _ d.adj.symm
  rw [isBridge_iff,not_not,reachable_deleteEdges_iff_exists_walk] at nb
  obtain ⟨q,hq⟩ := nb
  let p := Walk.cons d.adj q.toPath.val
  have hc : p.IsCycle := by
    apply Path.cons_isCycle
    rw [Sym2.eq_swap]
    intro h
    exact hq (Walk.edges_toPath_subset_edges q h)
  exact ⟨p,hc,ENat.natCast_le_natCast.mp (hg.trans hc.egirth_le_length),by simp [p]⟩

theorem cycle_at_vertex (freeEdges : Bridgeless H) (hg : (g : ℕ∞) ≤ H.egirth)
    (hx : x ∈ H.support) : ∃ p : H.Walk x x, p.IsCycle ∧ g ≤ p.length := by
  obtain ⟨y,h⟩ := H.mem_support.mp hx
  obtain ⟨p,hp,len,_⟩ := cycle_at_dart freeEdges hg ⟨(x,y),h⟩
  exact ⟨p,hp,len⟩

variable {p : H.Walk x x} {d : H.Dart} {i j : Bool}

theorem OnArc.backward (h : OnArc p.reverse n d r) (hr : r ≤ 8) :
    OnArc p (8*p.length - n) d r := by
  obtain ⟨k,hk,step⟩ := h
  rw [Walk.length_reverse] at hk
  let j := p.length - (k+1)
  have last : p.length-k = j+1 := by omega
  refine ⟨j,by omega,?_⟩
  simp only [Walk.getVert_reverse,last] at step
  rcases step with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact Or.inr ⟨b,a,by omega⟩
  · exact Or.inl ⟨b,a,by omega⟩

def ray (p : H.Walk x x) (i : Bool) := if i then p.reverse else p

@[simp] theorem ray_length (p : H.Walk x x) (i : Bool) : (ray p i).length = p.length := by
  cases i <;> simp [ray]

theorem ray_unique (ht : p.IsTrail) (hr : r ≤ 8) (short : n+m < 8*p.length)
    (a : OnArc (ray p i) n d r) (b : OnArc (ray p j) m d r) : i = j ∧ n = m := by
  cases i <;> cases j <;> simp only [ray, Bool.false_eq_true, ↓reduceIte] at a b
  · exact ⟨rfl,OnArc.unique ht a b⟩
  · have := OnArc.unique ht a (b.backward hr)
    omega
  · have := OnArc.unique ht (a.backward hr) b
    omega
  · exact ⟨rfl,OnArc.unique (ht.reverse p) a b⟩

end Multiplicidad.Tramos
