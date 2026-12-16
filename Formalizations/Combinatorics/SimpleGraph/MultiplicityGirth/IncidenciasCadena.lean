/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CadenasNucleo

/-!
# Recuento de incidencias por cadena y vértice

Cada clase de aristas se cuenta por sus incidencias en cada vértice del grafo simple. Sumando en los vértices se obtiene el doble del número de aristas de la clase. Sumando en las cadenas se obtiene el grado del vértice. En un vértice de grado dos, cada clase aporta cero o dos incidencias.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cuenta no identifica las dos incidencias de una misma cadena cuando vuelve al vértice de partida.

## Main results

* `ends_pos`: Criterio exacto de incidencia en un vértice
* `ends_at_two`: Una cadena en un vértice interior aporta dos incidencias o ninguna
* `ends_total`: Suma de grados de la cadena en todos los vértices
* `ends_partition`: Suma de todas las incidencias de un único vértice
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Nucleos
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {i : Chain G}

def ends (i : Chain G) (x : V) : Nat :=
  ∑ e : G.edgeSet, if chain e = i then (if x ∈ e.val then 1 else 0) else 0

theorem ends_pos : 0 < ends i x ↔ ∃ e : G.edgeSet, chain e = i ∧ x ∈ e.val := by
  constructor
  · intro h
    by_contra! no
    have eq : ends i x = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      by_cases hi : chain e = i
      · simp [hi,no e hi]
      simp [hi]
    omega
  · rintro ⟨e,hi,hx⟩
    have low := Finset.single_le_sum (s := Finset.univ)
      (f := fun a : G.edgeSet => if chain a = i then (if x ∈ a.val then 1 else 0) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    simp only [hi,hx,↓reduceIte] at low
    exact low

theorem incident_sum (G : SimpleGraph V) (x : V) :
    (∑ e : G.edgeSet, if x ∈ e.val then 1 else 0 : Nat) = G.degree x := by
  have eq := full_cost G (fun e => if x ∈ e then (1 : Nat) else 0)
  rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter]
  simpa only [cost,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] using eq

theorem ends_at_two (hx : G.degree x = 2) (i : Chain G) : ends i x = 0 ∨ ends i x = 2 := by
  rcases Nat.eq_zero_or_pos (ends i x) with h|h
  · exact Or.inl h
  obtain ⟨e,hi,he⟩ := ends_pos.mp h
  right
  rw [← hx,← incident_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : x ∈ f.val
  · have eq : chain f = i := (same_chain ⟨x,hx,hf,he⟩).trans hi
    simp [eq]
  simp [hf]

theorem edge_ends (e : G.edgeSet) :
    (∑ x : V, if x ∈ e.val then 1 else 0 : Nat) = 2 := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have a : G.Adj u v := he
    have eq : Finset.univ.filter (fun x : V => x ∈ s(u,v)) = {u,v} := by
      ext x
      simp [Sym2.mem_iff]
    change (∑ x : V, if x ∈ s(u,v) then 1 else 0 : Nat) = 2
    rw [← Finset.sum_filter,eq,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_pair a.ne]

theorem ends_total (i : Chain G) :
    (∑ x, ends i x) = 2 * (Finset.univ.filter (fun e : G.edgeSet => chain e = i)).card := by
  unfold ends
  simp_rw [← Finset.sum_filter (p := fun e : G.edgeSet => chain e = i)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun e _ => edge_ends e),Finset.sum_const,smul_eq_mul,mul_comm]

theorem ends_partition [Fintype (Chain G)] (x : V) :
    (∑ i : Chain G, ends i x) = G.degree x := by
  unfold ends
  rw [Finset.sum_comm, ← incident_sum]
  simp

end

end Multiplicidad.Ciclos
