/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PuertosPositivos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.IncidenciasPuertos

/-!
# Una pareja de incidencias de colores opuestos por vértice variable

Para los datos de las dos filas, en cada vértice de la diferencia
simétrica se elige una arista de cada color. Ambas se asignan al
primer puerto y las restantes al segundo. Si el grado variable es
dos, sólo queda activo el primero. La elección no depende de la
longitud de los enlaces. Se especifica el grafo de puertos K.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Elección de incidencias permitida en los vértices de grado cuatro del artículo.

## Main results

* `Duo.pair_edges`: Existen incidencias de ambos colores en cada vértice variable.
* `Duo.paired_spec`: Selección de exactamente una arista por color y vértice variable.
* `Duo.K`: Grafo con dos puertos formales por vértice, admitiendo puertos aislados.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota Multiplicidad.Puertos
open scoped symmDiff Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : Nat}
variable (D : Duo G p)

theorem Duo.pair_edges {x : V} (hx : x ∈ D.H.support) :
    ∃ a b, a ∈ Cuota.star (D.left \ D.right) x ∧
      b ∈ Cuota.star (D.right \ D.left) x := by
  have t := Multiplicidad.Saturacion.hit_identity D.left D.right x
  have pos := (D.at_port hx).1
  unfold Duo.delta at pos
  rw [← D.same x] at t
  have card (A B : Finset (Sym2 V)) :
      hits (A \ B) x + hits (A ∩ B) x = hits A x := by
    have d : Cuota.star (A \ B) x = Cuota.star A x \ Cuota.star B x := by
      ext e
      simp only [Cuota.star,Finset.mem_filter,Finset.mem_sdiff]
      tauto
    have m : Cuota.star (A ∩ B) x = Cuota.star A x ∩ Cuota.star B x := by
      ext e
      simp only [Cuota.star,Finset.mem_filter,Finset.mem_inter]
      tauto
    unfold hits
    rw [d,m,Finset.card_sdiff_add_card_inter]
  have c := card D.left D.right
  have d := card D.right D.left
  rw [Finset.inter_comm,← D.same x] at d
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < hits (D.left \ D.right) x by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < hits (D.right \ D.left) x by omega)
  exact ⟨a,b,ha,hb⟩

theorem Duo.pair_set {x : V} (hx : x ∈ D.H.support) :
    ∃ s : Finset (Sym2 V), s ⊆ Cuota.star D.delta x ∧ s.card = 2 ∧
      (s ∩ D.left).card = 1 ∧ (s ∩ D.right).card = 1 := by
  obtain ⟨a,b,ha,hb⟩ := D.pair_edges hx
  obtain ⟨ta,xa⟩ := Finset.mem_filter.mp ha
  obtain ⟨tb,xb⟩ := Finset.mem_filter.mp hb
  obtain ⟨l,n⟩ := Finset.mem_sdiff.mp ta
  obtain ⟨r,m⟩ := Finset.mem_sdiff.mp tb
  have diff : a ≠ b := fun h => n (h.symm ▸ r)
  refine ⟨{a,b},?_,by simp [diff],?_,?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with h|h
    · subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inl ⟨l,n⟩),xa⟩
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inr ⟨r,m⟩),xb⟩
  · have eq : ({a,b} : Finset _) ∩ D.left = {a} := by
      ext e
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [eq,Finset.card_singleton]
  · have eq : ({a,b} : Finset _) ∩ D.right = {b} := by
      ext e
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [eq,Finset.card_singleton]

def Duo.paired (x : V) : Finset (Sym2 V) :=
  if h : x ∈ D.H.support then (D.pair_set h).choose else ∅

theorem Duo.paired_spec {x : V} (hx : x ∈ D.H.support) :
    D.paired x ⊆ Cuota.star D.delta x ∧ (D.paired x).card = 2 ∧
      (D.paired x ∩ D.left).card = 1 ∧ (D.paired x ∩ D.right).card = 1 := by
  rw [Duo.paired,dite_eq_left hx]
  exact (D.pair_set hx).choose_spec

def Duo.tag : Tag V := fun x e => decide (e ∉ D.paired x)

def Duo.K := splitGraph D.H D.tag

end

end Multiplicidad.Pareja
