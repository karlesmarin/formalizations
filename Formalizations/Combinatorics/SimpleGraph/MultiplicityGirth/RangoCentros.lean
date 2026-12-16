/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BolasCentros
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LecturaBinaria
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AcordesCamino

/-!
# Rango de un grafo sin puentes por trazos entre centros

A cada vértice x se le fija un recorrido P(x) de coste a lo sumo 2h
hasta su centro. Para una arista xy la diferencia simétrica de los dos
recorridos y la arista tiene a lo sumo 4h+1 lados. Si 8h+2 < g, solo
depende del par de centros. Las lecturas binarias dan m ≤ v+c² para c
centros. Como también representan todas las componentes del soporte,
b ≤ c²+c. Para g≥72 existen tales centros con cg ≤ 5v. Se admiten
componentes disjuntas, vértices aislados y soporte vacío.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Segunda estimación de dispersión y cota final del rango de la parte variable. Se usa el grafo sin puentes, no una cota sobre su grado máximo.

## Main results

* `rank_by_centers`: Control del primer número de Betti a partir de la cobertura.
* `sparse_cover`: Cobertura y cota del rango válidas simultáneamente.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Betti
open scoped ENat Classical symmDiff

variable {V : Type} [Fintype V] {H : SimpleGraph V} {g h : Nat}

theorem rank_by_centers (hg : (g : ℕ∞) ≤ H.egirth) (small : 8*h+2 < g)
    {C : Finset H.support} (cover : ∀ x : H.support, ∃ a : C, Close H (2*h) a.val x) :
    betti H ≤ C.card^2 + C.card := by
  have count := components_le cover
  choose label near using cover
  choose P good len using fun x => (near x).trace
  let valid (a : C × C) (T : Finset (Sym2 V)) :=
    Trace H a.1.val.val a.2.val.val T ∧ T.card ≤ 4*h+1
  have pick (a : C × C) : ∃ T, ∀ U, valid a U → U = T := by
    by_cases ok : ∃ U, valid a U
    · obtain ⟨T,ht,d⟩ := ok
      refine ⟨T,?_⟩
      rintro U ⟨hu,e⟩
      exact short_unique hg hu ht (by omega)
    · exact ⟨∅,fun U h => False.elim (ok ⟨U,h⟩)⟩
  choose R identify using pick
  have generate : ∀ e : H.edgeSet, ∃ x y i, (P x ∆ {e.val}) ∆ P y = R i := by
    intro e
    obtain ⟨a,b,adj,eq⟩ := name_edge e.property
    let x : H.support := ⟨a,adj.mem_support_left⟩
    let y : H.support := ⟨b,adj.mem_support_right⟩
    refine ⟨x,y,(label x,label y),identify _ _ ⟨?_,?_⟩⟩
    · have he : Trace H x.val y.val {e.val} := by rw [eq]; exact edge_trace adj
      exact ((good x).join he).join (good y).symm
    · have a₁ := len x
      have a₂ := len y
      have first := diff_size (P x) {e.val}
      rw [Finset.card_singleton] at first
      have second := diff_size (P x ∆ {e.val}) (P y)
      omega
  have m := read_bound P R generate
  rw [Fintype.card_prod,Fintype.card_coe] at m
  unfold betti
  rw [sq]
  omega

theorem sparse_cover (hg : (g : ℕ∞) ≤ H.egirth) (lg : 72 ≤ g) (freeEdges : Bridgeless H) :
    ∃ c : Nat, c*g ≤ 5*Nat.card H.support ∧ betti H ≤ c^2+c := by
  let h := (g-3)/8
  obtain ⟨C,sep,cover⟩ := centers_exist H (2*h)
  have size := center_capacity freeEdges hg (by omega : 2*h < g) C sep
  refine ⟨C.card,?_,rank_by_centers hg (by omega) cover⟩
  have span : g ≤ 5*(2*h+1) := by omega
  calc
    _ ≤ C.card * (5*(2*h+1)) := Nat.mul_le_mul_left _ span
    _ = 5*(C.card * (2*h+1)) := Nat.mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ size

end Multiplicidad.Dispersion
