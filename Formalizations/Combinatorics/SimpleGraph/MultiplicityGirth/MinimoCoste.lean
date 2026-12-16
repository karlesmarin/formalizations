/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorteCoste
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid

/-!
# Existencia de un minimizador real del coste de un grafo

Se demuestra que Planar.cost es un mínimo alcanzado siempre que el conjunto de aristas del grafo simple sea finito. Se recorta cada peso al intervalo [0,1] y se minimiza una función continua en un producto compacto cerrado por las restricciones de los ciclos. El conjunto factible contiene la asignación unitaria.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba no exige planaridad, conexidad ni positividad estricta de las longitudes.

## Main results

* `choices_compact`: Compacidad del conjunto factible de pesos recortados
* `cost_minimum`: La función definida por ínfimo coincide con un mínimo alcanzado
-/

@[expose] public section

namespace Multiplicidad.Planar

open SimpleGraph
open scoped ENat Classical
noncomputable section

variable {V : Type} [DecidableEq V] (H : SimpleGraph V)

def choices : Set (Sym2 V → ℝ) :=
  Set.Icc (0 : Sym2 V → ℝ) 1 ∩
    {w | ∀ x (P : H.Walk x x), P.IsCycle → 1 ≤ ∑ e ∈ P.edges.toFinset, w e}

theorem included {w : Sym2 V → ℝ} (h : w ∈ choices H) : Feasible H 1 w :=
  ⟨fun e _ => h.1.1 e,h.2⟩

theorem clip_in {w : Sym2 V → ℝ} (h : Feasible H 1 w) : cap w ∈ choices H :=
  ⟨cap_interval w,(cap_feasible h).2⟩

theorem choices_nonempty : (choices H).Nonempty := by
  have g : (↑(1 : Nat) : ℕ∞) ≤ H.egirth := le_trans
    (by norm_num : (↑(1 : Nat) : ℕ∞) ≤ 3) H.three_le_egirth
  have a : Feasible H 1 (fun _ => 1) := by simpa using unit_weight g
  exact ⟨_,clip_in H a⟩

omit [DecidableEq V] in
theorem total_continuous (S : Finset (Sym2 V)) :
    Continuous (fun w : Sym2 V → ℝ => ∑ e ∈ S, w e) :=
  continuous_finsetSum _ (fun e _ => continuous_apply e)

theorem choices_compact : IsCompact (choices H) := by
  unfold choices
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun P => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (total_continuous P.edges.toFinset)

variable [Fintype H.edgeSet]

theorem cost_minimum :
    IsLeast {x : ℝ | ∃ w, Feasible H 1 w ∧ x = ∑ e ∈ H.edgeFinset, w e} (cost H) := by
  obtain ⟨w,ok,least⟩ := (choices_compact H).exists_isMinOn (choices_nonempty H)
    (total_continuous H.edgeFinset).continuousOn
  have h : IsLeast {x : ℝ | ∃ u, Feasible H 1 u ∧ x = ∑ e ∈ H.edgeFinset, u e}
      (∑ e ∈ H.edgeFinset, w e) := by
    refine ⟨⟨w,included H ok,rfl⟩,?_⟩
    rintro x ⟨u,hu,rfl⟩
    exact (least (clip_in H hu)).trans (cap_cost hu)
  rw [cost,h.csInf_eq]
  exact h

end

end Multiplicidad.Planar
