/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BloquesCamino

/-!
# Dispersión de acordes en un grafo con camino hamiltoniano

Si N bloques de a lo sumo L vértices cubren un camino hamiltoniano
y 8L ≤ g, cada acorde produce un trazo entre dos anclas de longitud
a lo sumo 2L−1. Cuatro cuestan a lo sumo 8L−4, estrictamente menos que g.
El número de aristas ajenas al camino satisface la cota cuadrática de
las incidencias sin rectángulos. La cota es válida para el ambiente
entero aun cuando sea mayor que la unión de los caminos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primera estimación combinatoria que permite prescindir de la cota externa de dispersión en el intervalo de 16 a 18 caminos.

## Main results

* `chords_square`: Cota para el número de acordes en función del número de bloques.
* `chords_quadratic`: Especialización a orden a lo sumo g² y g≥72.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Cuota
open scoped ENat Classical symmDiff

variable {V : Type} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
variable {g N L : Nat}

theorem name_edge {e : Sym2 V} (h : e ∈ G.edgeSet) : ∃ x y, G.Adj x y ∧ e = s(x,y) := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨x,y,h,rfl⟩

variable [Fintype V] [DecidableEq V]

theorem chords_square (hp : p.IsHamiltonian) (hg : (g : ℕ∞) ≤ G.egirth)
    (hL : 0 < L) (width : 8*L ≤ g) (cap : p.length < N*L) :
    (Nat.card G.edgeSet - p.edges.toFinset.card)^2 ≤ 2*N^3 := by
  obtain ⟨center,label,P,hP⟩ := anchors hp hL cap
  let chords := edges G \ p.edges.toFinset
  have sub : p.edges.toFinset ⊆ edges G :=
    fun _ h => mem_edges.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp h))
  have card : Fintype.card (↥chords) = Nat.card G.edgeSet - p.edges.toFinset.card := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset sub,size]
  have ends (e : chords) : ∃ x y, G.Adj x y ∧ e.val = s(x,y) :=
    name_edge (mem_edges.mp (Finset.mem_sdiff.mp e.property).1)
  choose x y adj id using ends
  let T (a : chords) := (P (x a) ∆ {a.val}) ∆ P (y a)
  have path (a : chords) : Trace G (center (label (x a))) (center (label (y a))) (T a) := by
    have e : Trace G (x a) (y a) {a.val} := by rw [id a]; exact edge_trace (adj a)
    exact ((hP _).1.join e).join (hP _).1.symm
  have tag (a b : chords) : a.val ∈ T b ↔ a = b := by
    have out (z : V) : a.val ∉ P z :=
      fun h => (Finset.mem_sdiff.mp a.property).2 ((hP z).2.2 h)
    simp only [T,Finset.mem_symmDiff,out,Finset.mem_singleton,Subtype.ext_iff]
    tauto
  have small (a : chords) : 4*(T a).card < g := by
    have f := (hP (x a)).2.1
    have t := (hP (y a)).2.1
    have first := diff_size (P (x a)) {a.val}
    rw [Finset.card_singleton] at first
    have last := diff_size (P (x a) ∆ {a.val}) (P (y a))
    unfold T
    omega
  have bound := trace_square hg (fun a => label (x a)) (fun a => label (y a)) center T
    Subtype.val path tag small
  rw [card,Fintype.card_fin] at bound
  exact bound

theorem chords_quadratic (hp : p.IsHamiltonian) (hg : (g : ℕ∞) ≤ G.egirth)
    (lg : 72 ≤ g) (quad : Nat.card V ≤ g^2) :
    (Nat.card G.edgeSet - p.edges.toFinset.card)^2 ≤ 2*(9*g)^3 := by
  have k : g ≤ 9*(g/8) := by omega
  have a : g^2 ≤ 9*g*(g/8) := by
    rw [sq,Nat.mul_assoc,Nat.mul_left_comm 9]
    exact Nat.mul_le_mul_left g k
  have len : p.length+1 = Nat.card V := by
    rw [← Walk.length_support,hp.length_support,Nat.card_eq_fintype_card]
  exact chords_square hp hg (by omega : 0 < g/8) (by omega) (by omega)

end Multiplicidad.Dispersion
