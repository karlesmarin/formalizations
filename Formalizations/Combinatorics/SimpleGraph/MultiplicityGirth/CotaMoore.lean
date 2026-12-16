/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MediaMoore
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenPareja

/-!
# Cota elemental de Moore para la rama densa del teorema principal

Para un grafo simple finito no vacío de cintura al menos g≥3,
grado mínimo dos y grado medio al menos tres, se obtienen n≥h(h+1)
si g=2h y 2n≥2+3h(h−1) si g=2h−1. Se usa únicamente el recuento
de ramas por arista o por vértice, sin hipótesis de regularidad ni
resultados externos sobre cotas de Moore. Se incluyen las igualdades,
suficientes para la minimalidad.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre del recuento de Moore no estricto, con las hipótesis exactas de grado y cintura.

## Main results

* `moore_edge`: Árbol con centro en una arista.
* `moore_vertex`: Árbol con centro en un vértice.
* `moore_pair`: Las dos cotas requeridas en función de la paridad de g.
-/

@[expose] public section

namespace Multiplicidad.Moore

open SimpleGraph Multiplicidad.Pareja
open scoped ENat

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {g k : Nat}

theorem vertex_total (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*(k+1) < g) :
    Fintype.card V + total G k ≤ Fintype.card V * Fintype.card V := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun u _ => vertex_upper gir small u)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mul_one] at b
  exact b

theorem edge_total (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*k+1 < g) :
    2*total G k ≤ Fintype.card V * (∑ u, G.degree u) := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    Finset.sum_le_sum (s := G.neighborFinset u)
      (fun v hv => edge_upper gir small ((G.mem_neighborFinset u v).mp hv)))
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_neighborFinset_eq_degree,
    Nat.nsmul_eq_mul] at b
  rw [← Finset.sum_mul, Nat.mul_comm _ (Fintype.card V)] at b
  unfold total volume
  rw [two_mul]
  have sw := swap_arcs G (count G k)
  exact (Nat.add_le_add_left sw.le _).trans b

variable [Nonempty V]

theorem moore_edge (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*k+1 < g)
    (delta : ∀ v, 2 ≤ G.degree v) (avg : 3*Fintype.card V ≤ ∑ v, G.degree v) :
    (k+1)*(k+2) ≤ Fintype.card V := by
  have pos : 0 < ∑ v, G.degree v := (Nat.mul_pos (by decide : 0 < 3)
    (Fintype.card_pos (α := V))).trans_le avg
  exact Nat.le_of_mul_le_mul_right ((average_low delta avg k).trans (edge_total gir small)) pos

theorem moore_vertex (gir : (g : ℕ∞) ≤ G.egirth) (small : 2*(k+1) < g)
    (delta : ∀ v, 2 ≤ G.degree v) (avg : 3*Fintype.card V ≤ ∑ v, G.degree v) :
    2+3*(k+1)*(k+2) ≤ 2*Fintype.card V := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := V))
  linarith only [vertex_total gir small,average_low delta avg k,
    Nat.mul_le_mul_right ((k+1)*(k+2)) avg]

theorem moore_pair (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth)
    (delta : ∀ v, 2 ≤ G.degree v) (avg : 3*Fintype.card V ≤ ∑ v, G.degree v) :
    (g%2 = 0 → half g*(half g+1) ≤ Nat.card V) ∧
    (g%2 = 1 → 2+3*half g*(half g-1) ≤ 2*Nat.card V) := by
  obtain ⟨a,b,c⟩ := params hg
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro o
    have m := moore_edge (k := half g-1) gir (by omega) delta avg
    rwa [show half g-1+1 = half g by omega,show half g-1+2 = half g+1 by omega] at m
  · intro o
    have m := moore_vertex (k := half g-2) gir (by omega) delta avg
    rw [show half g-2+1 = half g-1 by omega,show half g-2+2 = half g by omega] at m
    linarith only [m]

end Multiplicidad.Moore
