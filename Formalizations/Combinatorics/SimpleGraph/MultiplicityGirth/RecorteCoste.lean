/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CostePlanar

/-!
# Acotación de las longitudes del problema métrico

Para longitudes reales factibles con exigencia uno en cada ciclo, recortar cada coordenada al intervalo cerrado [0,1] conserva la factibilidad y no aumenta el coste total. La demostración cubre coordenadas fuera del grafo y permite pesos nulos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La acotación prepara la existencia del mínimo en grafos simples finitos. No utiliza datos de una inmersión plana.

## Main results

* `cap_feasible`: Factibilidad tras el recorte de coordenadas
* `cap_cost`: El recorte no aumenta el peso total de las aristas presentes
-/

@[expose] public section

namespace Multiplicidad.Planar

open SimpleGraph

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {w : Sym2 V → ℝ}

noncomputable def cap (w : Sym2 V → ℝ) (e : Sym2 V) := min 1 (max 0 (w e))

omit [DecidableEq V] in
theorem cap_interval (w : Sym2 V → ℝ) : cap w ∈ Set.Icc (0 : Sym2 V → ℝ) 1 :=
  ⟨fun _ => le_min zero_le_one (le_max_left _ _),fun _ => min_le_left _ _⟩

omit [DecidableEq V] in
theorem cap_sum (S : Finset (Sym2 V)) (h : 1 ≤ ∑ e ∈ S, w e) :
    1 ≤ ∑ e ∈ S, cap w e := by
  by_cases high : ∃ e ∈ S, 1 ≤ w e
  · obtain ⟨e,he,big⟩ := high
    have low : cap w e ≤ ∑ i ∈ S, cap w i :=
      Finset.single_le_sum (f := cap w) (fun i _ => (cap_interval w).1 i) he
    rwa [cap,min_eq_left (big.trans (le_max_right _ _))] at low
  push Not at high
  exact h.trans (Finset.sum_le_sum fun e he =>
    le_min (high e he).le (le_max_right _ _))

theorem cap_feasible (hw : Feasible H 1 w) : Feasible H 1 (cap w) :=
  ⟨fun e _ => (cap_interval w).1 e,fun x P h => cap_sum _ (hw.2 x P h)⟩

variable [Fintype H.edgeSet]

theorem cap_cost (hw : Feasible H 1 w) :
    (∑ e ∈ H.edgeFinset, cap w e) ≤ ∑ e ∈ H.edgeFinset, w e := by
  have each (e : Sym2 V) (he : e ∈ H.edgeFinset) : cap w e ≤ w e := by
    rw [cap,max_eq_right (hw.1 _ (mem_edgeFinset.mp he))]
    exact min_le_right _ _
  exact Finset.sum_le_sum each

end Multiplicidad.Planar
