/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotasGlobales
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Omisiones y rangos de la unión y el grafo variable

Se forma la unión de los conjuntos de aristas de una familia de recorridos.
Si cada fila tiene n−1 aristas y la unión no es vacía, el número m de
aristas variables satisface m≤kB con B el rango de la unión. También se
comprueban las cotas M≤kn, m≤M y las cotas de los rangos por sus respectivos
números de aristas. La cintura de un ambiente simple se hereda en ambos
grafos. No se presupone que el ambiente sea exactamente la unión.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Entrada combinatoria de la estimación inferior del Teorema 9.

## Main results

* `rank_le_edges`: El rango con aislados descartados no supera el número de aristas.
* `join_estimates`: Recuento de las aristas de la unión y de las omisiones.
* `join_girth`: Cintura heredada de la unión y de la parte variable.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Cuota
open scoped ENat Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (S : ι → Finset (Sym2 V))

omit [Fintype V] [DecidableEq V] in
def joined : SimpleGraph V := fromEdgeSet {e | ∃ i, e ∈ S i}

omit [Fintype V] [DecidableEq V] in
theorem join_le (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) : joined S ≤ G := by
  intro x y he
  obtain ⟨i,h⟩ := he.1
  exact hs i _ h

omit [Fintype V] [DecidableEq V] in
theorem variable_le : variableGraph S ≤ joined S := by
  intro x y he
  obtain ⟨i,_,h,_⟩ := he.1
  exact ⟨⟨i,h⟩,he.2⟩

omit [Fintype V] [DecidableEq V] in
theorem join_mem (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet) :
    ∀ i e, e ∈ S i → e ∈ (joined S).edgeSet := by
  intro i e he
  rw [joined,edgeSet_fromEdgeSet]
  exact ⟨⟨i,he⟩,G.not_isDiag_of_mem_edgeSet (hs i e he)⟩

omit [DecidableEq V] in
theorem rank_le_edges (H : SimpleGraph V) : betti H ≤ Nat.card H.edgeSet := by
  have cmp : Nat.card (H.induce H.support).ConnectedComponent ≤ Nat.card H.support :=
    Nat.card_le_card_of_surjective (H.induce H.support).connectedComponentMk
      (fun a => Quot.exists_rep a)
  unfold betti
  omega

omit [DecidableEq V] in
theorem rank_ge_excess (H : SimpleGraph V) (ne : 0 < Nat.card H.edgeSet) :
    Nat.card H.edgeSet + 1 ≤ betti H + Nat.card V := by
  have sub : Nat.card H.support ≤ Nat.card V :=
    Nat.card_le_card_of_injective (Subtype.val : H.support → V) Subtype.val_injective
  have hit : H.support.Nonempty := by
    obtain ⟨⟨e,he⟩⟩ := (Nat.card_pos_iff.mp ne).1
    induction e using Sym2.ind with
    | _ x y => exact ⟨x, (show H.Adj x y from he).mem_support_left⟩
  let _ : Nonempty H.support := hit.to_subtype
  have one : 0 < Nat.card (H.induce H.support).ConnectedComponent := Nat.card_pos
  unfold betti
  omega

omit [DecidableEq V] in
theorem var_size_le : Nat.card (variableGraph S).edgeSet ≤ Nat.card (joined S).edgeSet := by
  rw [← size,← size]
  apply Finset.card_le_card
  intro e he
  exact mem_edges.mpr (edgeSet_mono (variable_le S) (mem_edges.mp he))

theorem join_estimates [Fintype ι] (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (rows : ∀ i, (S i).card + 1 = Nat.card V)
    (ne : 0 < Nat.card (variableGraph S).edgeSet) :
    let M := Nat.card (joined S).edgeSet
    let m := Nat.card (variableGraph S).edgeSet
    let k := Fintype.card ι
    m ≤ M ∧ M ≤ k * Nat.card V ∧ m ≤ k * betti (joined S) := by
  have sub : edges (joined S) ⊆ Finset.univ.biUnion S := by
    intro e he
    rw [mem_edges,joined,edgeSet_fromEdgeSet] at he
    obtain ⟨⟨i,hi⟩,_⟩ := he
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have lens : ∀ i, (S i).card = Nat.card V - 1 := fun i => by have := rows i; omega
  have low := var_size_le S
  refine ⟨low,?_,?_⟩
  · rw [← size]
    refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    simp only [lens, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  · refine (missing S (join_mem S hs) (Nat.card V - 1) lens).trans ?_
    apply Nat.mul_le_mul_left
    have := rank_ge_excess (joined S) (Nat.lt_of_lt_of_le ne low)
    omega

omit [Fintype V] [DecidableEq V] in
theorem join_girth (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    {g : Nat} (hg : (g : ℕ∞) ≤ G.egirth) :
    (g : ℕ∞) ≤ (joined S).egirth ∧ (g : ℕ∞) ≤ (variableGraph S).egirth := by
  have h := hg.trans (egirth_anti (join_le S hs))
  exact ⟨h,h.trans (egirth_anti (variable_le S))⟩

end

end Multiplicidad.Inferior
