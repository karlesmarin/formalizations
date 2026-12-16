/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleosFinitos
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid

/-!
# Existencia y recorte del mínimo real de cada núcleo

Para una familia finita no vacía de ciclos no vacíos sobre un conjunto finito de aristas se minimiza la suma de las longitudes reales no negativas que suman al menos uno en cada ciclo. El recorte de cada coordenada a uno preserva la factibilidad. La región recortada es compacta y el mínimo global se alcanza en ella.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba es válida para familias abstractas de subconjuntos, sin presuponer la representación por núcleos de grafos.

## Main results

* `clip_allowed`: El recorte a uno preserva la factibilidad de todas las restricciones
* `real_compact`: Compacidad del dominio recortado
* `real_minimum`: Existencia del mínimo real incluso frente a asignaciones no recortadas
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical

variable {E : Type} {A : Core E}
noncomputable section

def Allows (A : Core E) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ C ∈ A.cycles, 1 ≤ ∑ e ∈ C, x e

def box (A : Core E) : Set (E → ℝ) := {x | Allows A x ∧ ∀ e, x e ≤ 1}

theorem clip_allowed {x : E → ℝ} (h : Allows A x) : (fun e => min (x e) 1) ∈ box A := by
  refine ⟨⟨fun e => le_min (h.1 e) zero_le_one,?_⟩,fun e => min_le_right _ _⟩
  intro C hC
  by_cases below : ∀ e ∈ C, x e ≤ 1
  · have eq := Finset.sum_congr (s₁ := C) rfl (fun e he => min_eq_left (below e he))
    exact eq.ge.trans' (h.2 C hC)
  push Not at below
  obtain ⟨e,he,big⟩ := below
  exact (min_eq_right big.le).ge.trans
    (Finset.single_le_sum (f := fun i => min (x i) 1)
      (fun i _ => le_min (h.1 i) zero_le_one) he)

theorem real_nonempty (A : Core E) : (box A).Nonempty := by
  refine ⟨fun _ => 1,⟨fun _ => zero_le_one,?_⟩,fun _ => le_rfl⟩
  intro C hC
  obtain ⟨e,he⟩ := A.proper C hC
  exact Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) he

theorem real_continuous (C : Finset E) : Continuous (fun x : E → ℝ => ∑ e ∈ C, x e) :=
  continuous_finsetSum _ (fun e _ => continuous_apply e)

theorem real_compact (A : Core E) : IsCompact (box A) := by
  have eq : box A = Set.Icc (0 : E → ℝ) 1 ∩
      {x | ∀ C ∈ A.cycles, 1 ≤ ∑ e ∈ C, x e} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [eq]
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun C => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (real_continuous C)

variable [Fintype E]

def price (A : Core E) : ℝ := sInf {c | ∃ x, Allows A x ∧ cost x = c}

theorem real_minimum (A : Core E) :
    (∃ x ∈ box A, cost x = price A) ∧ (∀ x, Allows A x → price A ≤ cost x) := by
  obtain ⟨x,hx,low⟩ := (real_compact A).exists_isMinOn (real_nonempty A)
    (real_continuous Finset.univ).continuousOn
  have h : IsLeast {c | ∃ y, Allows A y ∧ cost y = c} (cost x) := by
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro c ⟨y,hy,rfl⟩
    exact (low (clip_allowed hy)).trans (Finset.sum_le_sum (fun _ _ => min_le_left _ _))
  rw [price,h.csInf_eq]
  exact ⟨⟨x,hx,rfl⟩,fun y hy => h.2 ⟨y,hy,rfl⟩⟩

end

end Multiplicidad.Nucleos
