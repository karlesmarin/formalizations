/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BettiVariable
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Cintura y conjuntos de aristas de frontera nula

En un grafo simple finito, la cintura extendida es al menos g si y solo
si todo conjunto no vacío de aristas de frontera nula módulo dos tiene al
menos g aristas. La prueba detecta los puentes por la paridad de un corte.
Cada arista de uno de esos conjuntos pertenece a un ciclo del subgrafo que
forman. Se incluye el caso acíclico, de cintura extendida infinita.
La equivalencia se refiere al propio grafo. Una cota obtenida para el grafo
variable no excluye ciclos más breves en la unión de los recorridos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Prueba del criterio interno de cintura del artículo. Usa la incidencia binaria y el lema de paridad de recorridos de BettiVariable.

## Main results

* `no_bridge`: Cada arista del conjunto evita ser puente por paridad del corte.
* `cycle_inside`: Un ciclo que contiene la arista elegida y está contenido en el conjunto.
* `girth_iff`: Criterio de cintura en términos de todos los conjuntos pares no vacíos.
-/

@[expose] public section

namespace Multiplicidad.Paridad

open SimpleGraph Multiplicidad.Betti
open scoped ENat Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

def EvenEdges (T : Finset (Sym2 V)) : Prop :=
  ∀ x, (∑ e ∈ T, pulse x e) = 0

variable [Fintype V] {T : Finset (Sym2 V)}

theorem cut_pair (f : V → ZMod 2) {a b : V} (hab : a ≠ b) :
    (∑ x, f x * pulse x s(a,b)) = f a + f b := by
  simp only [fun x => pulse_pair x hab, mul_add, Finset.sum_add_distrib]
  simp [point, mul_ite]

theorem no_bridge (ht : ∀ e ∈ T, e ∈ G.edgeSet) (hp : EvenEdges T)
    {e : Sym2 V} (he : e ∈ T) : ¬ G.IsBridge e := by
  induction e using Sym2.ind with
  | _ u v =>
    intro h
    let D := G.deleteEdges {s(u,v)}
    let f : V → ZMod 2 := fun x => if D.Reachable u x then 1 else 0
    have fu : f u = 1 := by simp [f]
    have fv : f v = 0 := by
      exact ite_eq_right (show ¬ D.Reachable u v from isBridge_iff.mp h)
    have hzero : (∑ e ∈ T, ∑ x, f x * pulse x e) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, show ∀ x, (∑ e ∈ T, pulse x e) = 0 from hp, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single s(u,v)] at hzero
    · have a : G.Adj u v := ht _ he
      rw [cut_pair f a.ne, fu, fv, add_zero] at hzero
      exact one_ne_zero hzero
    · intro e he' hn
      induction e using Sym2.ind with
      | _ a b =>
        have ha : G.Adj a b := ht _ he'
        have hd : D.Adj a b := deleteEdges_adj.mpr ⟨ha, hn⟩
        have eq : D.Reachable u a ↔ D.Reachable u b :=
          ⟨fun h => h.trans hd.reachable, fun h => h.trans hd.symm.reachable⟩
        have ff : f a = f b := by simp only [f, eq]
        rw [cut_pair f ha.ne, ff, ZModModule.add_self]
    · exact fun hn => False.elim (hn he)

theorem cycle_inside (ht : ∀ e ∈ T, e ∈ G.edgeSet) (hp : EvenEdges T)
    {e : Sym2 V} (he : e ∈ T) :
    ∃ (u : V) (w : (fromEdgeSet (T : Set (Sym2 V))).Walk u u),
      w.IsCycle ∧ e ∈ w.edges ∧ w.edges.toFinset ⊆ T := by
  let H := fromEdgeSet (T : Set (Sym2 V))
  have hs : ∀ a ∈ T, a ∈ H.edgeSet := by
    intro a ha
    unfold H
    rw [edgeSet_fromEdgeSet]
    exact ⟨ha, G.not_isDiag_of_mem_edgeSet (ht a ha)⟩
  have n := no_bridge hs hp he
  rw [isBridge_iff_forall_cycle_notMem (hs _ he)] at n
  push Not at n
  obtain ⟨u,w,hw,he'⟩ := n
  refine ⟨u,w,hw,he',?_⟩
  intro a ha
  have hh : a ∈ H.edgeSet := w.edges_subset_edgeSet (List.mem_toFinset.mp ha)
  unfold H at hh
  rw [edgeSet_fromEdgeSet] at hh
  exact hh.1

theorem girth_iff (G : SimpleGraph V) (g : ℕ) :
    (g : ℕ∞) ≤ G.egirth ↔
      ∀ T : Finset (Sym2 V), (∀ e ∈ T, e ∈ G.edgeSet) → EvenEdges T →
        T.Nonempty → g ≤ T.card := by
  constructor
  · intro hg T ht hp ne
    obtain ⟨e,he⟩ := ne
    obtain ⟨u,w,hw,_,sub⟩ := cycle_inside ht hp he
    have hle : fromEdgeSet (T : Set (Sym2 V)) ≤ G := by
      intro x y h
      exact ht _ h.1
    have b := ENat.natCast_le_natCast.mp ((hg.trans (egirth_anti hle)).trans hw.egirth_le_length)
    have c := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup hw.isCircuit.isTrail.edges_nodup, Walk.length_edges] at c
    exact b.trans c
  · intro h
    apply le_egirth.mpr
    intro u w hw
    have len : w.edges.toFinset.card = w.length := by
      rw [List.toFinset_card_of_nodup hw.isCircuit.isTrail.edges_nodup, Walk.length_edges]
    apply ENat.natCast_le_natCast.mpr
    rw [← len]
    apply h
    · exact fun e he => w.edges_subset_edgeSet (List.mem_toFinset.mp he)
    · intro x
      rw [trail_parity w hw.isCircuit.isTrail.edges_nodup, ZModModule.add_self]
    · apply Finset.card_pos.mp
      rw [len]
      exact lt_of_lt_of_le (by decide : 0 < 3) hw.isCircuit.three_le_length

end

end Multiplicidad.Paridad
