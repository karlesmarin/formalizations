/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ArcosUnicos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EnlacesNulos

/-!
# Alternancia de colores en la diferencia simétrica

La ausencia de vértices de grado cuatro convierte al único ciclo de longitud 2r en una sucesión alternante de aristas de las dos filas. Si r es par, las aristas con índices antípodas son de igual color. No se presupone que los puertos estén cubiertos por enlaces.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Se usa el recuento de puertos nulos y la igualdad de incidencias por vértice de las dos filas.

## Main results

* `Circle.flips`: Alternancia de dos aristas sucesivas
* `Circle.opposite_color`: Coincidencia de color en posiciones antípodas para r par
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota
open scoped Classical symmDiff

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p i : Nat}
variable {D : Duo G p} (C : Circle D)

include C in
theorem Circle.regular {x : V} (hx : x ∈ D.H.support) : hits D.delta x = 2 := by
  rcases (D.at_port hx).1 with h|h
  · exact h
  have nz : 0 < D.zeros.card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hx,h⟩⟩
  have t := D.zero_count
  rw [C.support_size] at t
  omega

theorem Circle.flips (hi : i < 2*D.r) :
    C.edge (succAt D.r i) ∈ D.left ↔ C.edge i ∉ D.left := by
  let j := succAt D.r i
  have hj : j < 2*D.r := (succ_spec hi).1
  let x := C.atPos j
  have hx : x ∈ D.H.support := C.atPort hj
  have neq : C.edge i ≠ C.edge j := by
    intro e
    exact (succ_spec hi).2 (C.distinct hi hj e).symm
  have pair : ({C.edge i,C.edge j} : Finset (Sym2 V)) = Cuota.star D.delta x := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      rcases Finset.mem_insert.mp he with h|h
      · rw [h]
        exact Finset.mem_filter.mpr ⟨C.variable hi,by simp [Circle.edge,x,j]⟩
      · rw [Finset.mem_singleton.mp h]
        exact Finset.mem_filter.mpr ⟨C.variable hj,by simp [Circle.edge,x]⟩
    · have h := C.regular hx
      unfold hits at h
      simp [h,neq]
  obtain ⟨a,b,ha,hb⟩ := D.pair_edges hx
  obtain ⟨aa,xa⟩ := Finset.mem_filter.mp ha
  obtain ⟨bb,xb⟩ := Finset.mem_filter.mp hb
  obtain ⟨al,ar⟩ := Finset.mem_sdiff.mp aa
  obtain ⟨br,bl⟩ := Finset.mem_sdiff.mp bb
  have sa : a ∈ Cuota.star D.delta x :=
    Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inl ⟨al,ar⟩),xa⟩
  have sb : b ∈ Cuota.star D.delta x :=
    Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inr ⟨br,bl⟩),xb⟩
  rw [← pair,Finset.mem_insert,Finset.mem_singleton] at sa sb
  change C.edge j ∈ D.left ↔ C.edge i ∉ D.left
  grind

theorem Circle.polarity (hi : i < 2*D.r) :
    C.edge i ∈ D.left ↔ (i%2 = 0 ↔ C.edge 0 ∈ D.left) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < 2*D.r := by omega
    have d := C.flips h
    rw [show succAt D.r i = i+1 by exact ite_eq_left hi,ih h] at d
    have p : (i+1)%2 = 0 ↔ ¬i%2 = 0 := by omega
    rw [p,d]
    tauto

theorem Circle.opposite_color (hi : i < 2*D.r) (even : D.r%2 = 0) :
    C.edge (antipode D.r i) ∈ D.left ↔ C.edge i ∈ D.left := by
  have eq : antipode D.r i % 2 = i%2 := by
    unfold antipode
    split <;> omega
  rw [C.polarity (anti_bound hi),C.polarity hi,eq]

end Multiplicidad.Pareja
