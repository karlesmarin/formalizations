/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TramosCamino
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaPar

/-!
# Distancias certificadas por conjuntos de aristas

Una conexión de x con y se certifica con un subconjunto de aristas
cuya frontera módulo dos es x+y. Se mide el coste en octavos de arista
para las dos retículas que se usan en el producto. Las conexiones se
suman por diferencia simétrica y el coste no aumenta. No se presupone
conexión global ni hace falta escoger caminos mínimos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Base de las desigualdades de separación por suma módulo dos.

## Main results

* `Trace.join`: Composición por diferencia simétrica.
* `Reach.trans`: Suma de costes de dos conexiones.
* `Reach.walk`: Todo recorrido da una conexión de coste ocho veces su longitud.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Saturacion
open scoped symmDiff

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {x y z : V}
variable {A B : Finset (Sym2 V)} {a b : Nat}

def Trace (H : SimpleGraph V) (x y : V) (A : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ A, e ∈ H.edgeSet) ∧ ∀ w, (∑ e ∈ A, pulse w e) = point w x + point w y

def Reach (H : SimpleGraph V) (x y : V) (a : Nat) : Prop :=
  ∃ A : Finset (Sym2 V), Trace H x y A ∧ 8*A.card ≤ a

theorem Trace.symm (h : Trace H x y A) : Trace H y x A :=
  ⟨h.1,fun w => (h.2 w).trans (add_comm _ _)⟩

theorem Trace.lift (h : Trace H x y A) (sub : H ≤ G) : Trace G x y A :=
  ⟨fun _ he => edgeSet_mono sub (h.1 _ he),h.2⟩

theorem Trace.join (p : Trace H x y A) (q : Trace H y z B) : Trace H x z (A ∆ B) := by
  constructor
  · intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h,_⟩|⟨h,_⟩
    · exact p.1 _ h
    · exact q.1 _ h
  · intro w
    rw [pulse_add,p.2,q.2,add_assoc,← add_assoc (point w y),ZModModule.add_self,zero_add]

theorem diff_size (A B : Finset (Sym2 V)) : (A ∆ B).card ≤ A.card + B.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le ..)

theorem Reach.grow (h : Reach H x y a) (le : a ≤ b) : Reach H x y b := by
  obtain ⟨T,ht,c⟩ := h
  exact ⟨T,ht,c.trans le⟩

theorem Reach.symm (h : Reach H x y a) : Reach H y x a := by
  obtain ⟨T,ht,c⟩ := h
  exact ⟨T,ht.symm,c⟩

theorem Reach.trans (p : Reach H x y a) (q : Reach H y z b) : Reach H x z (a+b) := by
  obtain ⟨T,hT,c⟩ := p
  obtain ⟨U,hU,d⟩ := q
  exact ⟨_,hT.join hU,by have := diff_size T U; omega⟩

theorem Reach.refl (H : SimpleGraph V) (x : V) : Reach H x x 0 :=
  ⟨∅,⟨by simp, by simp [ZModModule.add_self]⟩,by simp⟩

theorem Reach.edge (h : H.Adj x y) : Reach H x y 8 := by
  refine ⟨{s(x,y)},⟨?_,?_⟩,by simp⟩
  · intro e he
    rw [Finset.mem_singleton.mp he]
    exact h
  · intro w
    rw [Finset.sum_singleton,pulse_pair w h.ne]

theorem Reach.walk (p : H.Walk x y) : Reach H x y (8*p.length) := by
  induction p with
  | nil => exact Reach.refl _ _
  | cons h p ih =>
    exact ((Reach.edge h).trans ih).grow (by rw [Walk.length_cons]; omega)

end Multiplicidad.Tramos
