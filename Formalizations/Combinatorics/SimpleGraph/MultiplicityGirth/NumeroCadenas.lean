/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.IncidenciasCadena

/-!
# Cota de 3b−3 cadenas en el núcleo de rango b

En un grafo simple finito conexo sin puentes y de rango b≥2, cada clase obtenida al suprimir los vértices de grado dos tiene un número par positivo de incidencias en los vértices de ramificación. Si no tuviera ninguna, la conexidad propagaría la clase por todos los vértices y el rango sería uno. El recuento en los extremos da a lo sumo 3b−3 cadenas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba cuenta las incidencias de los extremos de las cadenas con multiplicidad. El caso b=1 se excluye porque un circuito completo no tiene vértices de ramificación.

## Main results

* `tips_even`: Número par de incidencias de cada clase en los vértices de ramificación
* `tips_positive`: En rango al menos dos cada clase alcanza una ramificación
* `two_tips`: Al menos dos incidencias por clase
* `chain_count`: Límite 3b−3 para las clases de cadenas del núcleo
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def tips (i : Chain G) : Nat := ∑ x ∈ branches G, ends i x

theorem tips_even (min : ∀ x, 2 ≤ G.degree x) (i : Chain G) : 2 ∣ tips i := by
  let L := Finset.univ.filter (fun x => ¬3 ≤ G.degree x)
  have total : tips i + (∑ x ∈ L, ends i x) =
      2 * (Finset.univ.filter (fun e : G.edgeSet => chain e = i)).card := by
    unfold tips L branches
    rw [Finset.sum_filter_add_sum_filter_not,ends_total]
  have low : 2 ∣ ∑ x ∈ L, ends i x := by
    apply Finset.dvd_sum
    intro x hx
    have := min x
    have := (Finset.mem_filter.mp hx).2
    rcases ends_at_two (x := x) (by omega) i with eq|eq <;> simp [eq]
  exact (Nat.dvd_add_iff_left low).mpr ⟨_,total⟩

theorem tips_positive (conn : G.Connected) (rank : 2 ≤ betti G)
    (free : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (i : Chain G) : 0 < tips i := by
  by_contra! h
  have pos : 0 < betti G := by omega
  have not_high (x : V) (hx : 0 < ends i x) : x ∉ branches G := by
    intro high
    have le : ends i x ≤ tips i :=
      Finset.single_le_sum (f := ends i) (fun _ _ => Nat.zero_le _) high
    omega
  have step {x y : V} (a : G.Adj x y) (hx : 0 < ends i x) : 0 < ends i y := by
    have small : ¬ 3 ≤ G.degree x := fun z =>
      not_high x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
    have := min_degree conn pos free x
    obtain ⟨e,hi,he⟩ := ends_pos.mp hx
    have eq : chain (G := G) ⟨s(x,y),a⟩ = i :=
      (same_chain ⟨x,by omega,Sym2.mem_mk_left _ _,he⟩).trans hi
    exact ends_pos.mpr ⟨_,eq,Sym2.mem_mk_right _ _⟩
  have spread {x y : V} (P : G.Walk x y) : 0 < ends i x → 0 < ends i y := by
    induction P with
    | nil => exact id
    | cons a _ ih => exact fun hx => ih (step a hx)
  obtain ⟨e,hi⟩ := chain_onto G i
  have ex (p : Sym2 V) : ∃ x, x ∈ p := by
    induction p using Sym2.ind with
    | _ x y => exact ⟨x,Sym2.mem_mk_left _ _⟩
  obtain ⟨x,hx⟩ := ex e.val
  have empty : branches G = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y
    obtain ⟨P⟩ := conn x y
    exact not_high y (spread P (ends_pos.mpr ⟨e,hi,hx⟩))
  have eq := branch_identity conn pos free
  rw [empty,Finset.card_empty,Finset.sum_empty] at eq
  omega

theorem two_tips (conn : G.Connected) (rank : 2 ≤ betti G)
    (free : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (i : Chain G) : 2 ≤ tips i := by
  have p := tips_positive conn rank free i
  have d := tips_even (min_degree conn (by omega) free) i
  exact Nat.le_of_dvd p d

theorem chain_count (conn : G.Connected) (rank : 2 ≤ betti G)
    (free : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) : Nat.card (Chain G) ≤ 3*betti G-3 := by
  let _ := Fintype.ofSurjective _ (chain_onto G)
  have low : (∑ _i : Chain G, (2 : Nat)) ≤ ∑ i : Chain G, tips i :=
    Finset.sum_le_sum (fun i _ => two_tips conn rank free i)
  unfold tips at low
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    Finset.sum_comm,Finset.sum_congr rfl (fun x _ => ends_partition (G := G) x)] at low
  have high := (branch_limits conn (by omega) free).2
  omega

end

end Multiplicidad.Ciclos
