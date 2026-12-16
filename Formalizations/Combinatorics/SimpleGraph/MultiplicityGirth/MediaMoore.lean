/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SumaMoore
public import Mathlib.Tactic.Linarith

/-!
# Crecimiento medio de las ramas con grado medio al menos tres

Para un grafo simple finito de grado mínimo dos y grado medio
al menos tres se prueba que el total de extensiones de longitudes
cero a k, dividido por el número de aristas orientadas, alcanza
al menos (k+1)(k+2)/2. La desigualdad se escribe sin divisiones y
se obtiene sumando sobre vértices y usando (grado−3)²≥0. Se prueba
la versión no estricta, suficiente para la minimalidad.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma acumulada del promedio elemental para la pareja de recorridos.

## Main results

* `degree_growth`: Aportación mínima de cada grado al incremento total.
* `total_growth`: Incremento total a partir del grado medio.
* `average_low`: Cota triangular media hasta profundidad k.
-/

@[expose] public section

namespace Multiplicidad.Moore

open SimpleGraph

theorem degree_growth {d w k : Nat} (delta : 2 ≤ d) (size : d*(k+1) ≤ w) :
    2*w+d+4*(k+1)*d ≤ d*(1+w)+9*(k+1) := by
  have square : 6*d ≤ d*d+9 := by
    have t : 6*(d : ℤ) ≤ (d : ℤ)*d+9 := by linarith only [sq_nonneg ((d : ℤ)-3)]
    exact_mod_cast t
  have a := Nat.mul_le_mul_right (d-2) size
  have b := Nat.sub_add_cancel delta
  linarith only [a,Nat.mul_le_mul_right (k+1) square,congrArg (fun z => z*w) b,
    congrArg (fun z => z*d*(k+1)) b]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem total_growth (delta : ∀ v, 2 ≤ G.degree v)
    (avg : 3*Fintype.card V ≤ ∑ v, G.degree v) (k : Nat) :
    total G k + (k+2)*(∑ v, G.degree v) ≤ total G (k+1) := by
  have s := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => degree_growth (delta v) (volume_low delta v k))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at s
  rw [← Finset.mul_sum,← Finset.mul_sum] at s
  unfold total
  have b := total_step G k
  unfold total at b
  linarith only [s,b,Nat.mul_le_mul_right (k+1) avg]

theorem average_low (delta : ∀ v, 2 ≤ G.degree v)
    (avg : 3*Fintype.card V ≤ ∑ v, G.degree v) (k : Nat) :
    (k+1)*(k+2)*(∑ v, G.degree v) ≤ 2*total G k := by
  induction k with
  | zero =>
    have base : total G 0 = ∑ v, G.degree v := by
      unfold total volume
      simp only [count,Finset.sum_const,card_neighborFinset_eq_degree,Nat.nsmul_eq_mul,mul_one]
    rw [base]
  | succ k ih =>
    linarith only [ih,total_growth delta avg k]

end Multiplicidad.Moore
