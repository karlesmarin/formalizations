/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MarcasPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SeparacionTramos

/-!
# Enlaces positivos con dos extremos y soporte común

Los tramos entre marcas sucesivas proporcionan enlaces positivos
con cuerpos disjuntos y aristas comunes a las dos filas. Si hay q
enlaces, su longitud total más r+p no supera el orden n y q+r+p
es el número de vértices del soporte de la diferencia simétrica.
Los dos extremos de un mismo enlace son distintos. La desigualdad
de orden permite dejar sin recortar los tramos terminales comunes.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Datos de enlaces positivos para las ramas de círculo único y empaquetamiento.

## Main results

* `Duo.links`: Conversión de las dos filas en un sistema de enlaces positivos.
* `Links.separate`: Extremos distintos de un enlace positivo.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Cuota Multiplicidad.Paridad
open Multiplicidad.Betti
open scoped symmDiff Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : Nat}

structure Links (D : Duo G p) (I : Type) [Fintype I] where
  R : I → Strip G D.H
  common : ∀ i, (R i).body ⊆ D.left ∩ D.right
  dis : ∀ i j, i ≠ j → Disjoint (R i).body (R j).body
  count : Fintype.card I + (D.r+p) = Nat.card D.H.support
  length : D.r+p+(∑ i, (R i).body.card) ≤ Nat.card V

theorem Duo.links (D : Duo G p) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Links D I) := by
  obtain ⟨u,v,P,hp,sub,keep⟩ := D.open_left
  let I := free P D.H
  let R (i : I) := makeStrip hp.isPath i
  have count : I.card + (D.r+p) = Nat.card D.H.support := D.free_count hp sub keep
  refine ⟨I,inferInstance,⟨⟨R,?_,fun _ _ h => strip_disjoint hp.isPath h,?_,?_⟩⟩⟩
  · intro i e he
    have left := sub (strip_in_path hp.isPath i he)
    refine Finset.mem_inter.mpr ⟨left,?_⟩
    by_contra miss
    have hit : e ∈ D.delta := Finset.mem_symmDiff.mpr (Or.inl ⟨left,miss⟩)
    rw [← D.edge_delta,mem_edges] at hit
    exact (R i).outside e he hit
  · rw [Fintype.card_coe]
    exact count
  · have size := strip_total D.H hp
    change Nat.card D.H.support + (∑ i : I, (R i).body.card) ≤ Nat.card V + I.card at size
    omega

variable {D : Duo G p} {I : Type} [Fintype I] (T : Links D I)

theorem Links.separate (i : I) (b : Bool) : (T.R i).tip b ≠ (T.R i).tip (!b) := by
  intro eq
  have even : EvenEdges (T.R i).body := by
    intro x
    rw [((T.R i).trace b).2 x,eq,ZModModule.add_self]
  have sub : (T.R i).body ⊆ D.left := (T.common i).trans Finset.inter_subset_left
  have same := D.blue.whole sub even (T.R i).ne
  obtain ⟨e,he⟩ := D.changed
  obtain ⟨h,n⟩ := Finset.mem_sdiff.mp he
  rw [← same] at h
  exact n (Finset.mem_inter.mp (T.common i h)).2

theorem Links.incident (i : I) (b : Bool) :
    ∃ e ∈ (T.R i).body, (T.R i).tip b ∈ e := by
  by_contra! h
  have t := ((T.R i).trace b).2 ((T.R i).tip b)
  have z : (∑ e ∈ (T.R i).body, pulse ((T.R i).tip b) e) = 0 :=
    Finset.sum_eq_zero (fun e he => by simp [pulse,h e he])
  rw [z] at t
  simp [point,T.separate i b] at t

end Multiplicidad.Pareja
