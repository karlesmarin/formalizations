/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoComparacion
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CostePlanar

/-!
# Coste estrictamente inferior al plano en cada rango desde cuatro

Con peso 1/4 en cada arista de K₃,₃ y en cada una de las dos aristas de cada nuevo brazo, todo ciclo pesa al menos uno. En rango b=k+4 se obtiene un coste a lo sumo 9/4+k/2, estrictamente menor que (b+1)/2. En particular el modelo no admite los datos de cara de Drawing.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba aporta una cota superior por testigo. No afirma optimalidad del peso en este grafo ni un teorema topológico de planaridad.

## Main results

* `uniform`: Factibilidad del peso uniforme en todas las aristas
* `compare`: Separación estricta del coste plano desde rango cuatro
* `no_drawing`: Imposibilidad de un dibujo con los datos requeridos en CostePlanar
-/

@[expose] public section

namespace Multiplicidad.Planar.Comparison

open SimpleGraph Multiplicidad.Betti
open scoped ENat Classical
noncomputable section

theorem uniform (k : Nat) : Feasible (graph k) 1 (fun _ => 1/4) := by
  refine ⟨fun _ _ => by norm_num,?_⟩
  intro x P h
  have bound := (unit_weight (girth k)).2 x P h
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at bound
  rw [Finset.sum_const,nsmul_eq_mul]
  have h4 : (4 : ℝ) ≤ ↑P.edges.toFinset.card := by exact_mod_cast bound
  linarith only [h4]

theorem total (k : Nat) :
    (∑ _ ∈ (graph k).edgeFinset, (1/4 : ℝ)) = 9/4+(k : ℝ)/2 := by
  rw [Finset.sum_const,nsmul_eq_mul,edgeFinset_card,
    ← Nat.card_eq_fintype_card (α := (graph k).edgeSet),edge_card]
  push_cast
  ring

theorem cheap (k : Nat) : cost (graph k) ≤ 9/4+(k : ℝ)/2 := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro x ⟨w,ok,rfl⟩
    exact Finset.sum_nonneg fun e h => ok.1 _ (mem_edgeFinset.mp h)
  exact ⟨fun _ => 1/4,uniform k,(total k).symm⟩

theorem compare (k : Nat) :
    betti (graph k) = k+4 ∧ cost (graph k) ≤ 9/4+(k : ℝ)/2 ∧
      9/4+(k : ℝ)/2 < ((betti (graph k) : ℝ)+1)/2 := by
  refine ⟨rank k,cheap k,?_⟩
  rw [rank]
  push_cast
  linarith

theorem no_drawing (k : Nat) {F : Type} [Fintype F] :
    ¬Nonempty (Drawing (graph k) F) := by
  rintro ⟨D⟩
  have ne : (graph k).support.Nonempty := by
    rw [support_all]
    exact ⟨.inl none,Set.mem_univ _⟩
  have h := (planar_cost D ne).trans (cheap k)
  exact (not_le_of_gt (compare k).2.2) h

end

end Multiplicidad.Planar.Comparison
