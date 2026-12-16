/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaTheta

/-!
# Agudeza métrica en la theta plana como grafo simple

La theta de b+1 brazos de d+2 aristas tiene coste exactamente (b+1)/2 para todo b≥1. El mínimo se alcanza asignando a cada arista el recíproco de la cintura, con longitud total 1/2 por brazo. La cota universal usa el dibujo de caras efectivamente construido.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La igualdad se obtiene en el grafo simple y para las mismas longitudes reales no negativas de la definición Planar.Feasible. Aquí se certifica el coste de la theta, sin exigir una realización hamiltoniana en un grafo mayor.

## Main results

* `admissible`: Factibilidad del peso uniforme en todo ciclo
* `attained`: Mínimo alcanzado del coste métrico en la theta
* `exact_cost`: Valor del coste de la construcción en Planar.cost
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph Multiplicidad.Betti
open scoped ENat Classical
noncomputable section

variable {b d : Nat}

def price (d : Nat) : ℝ := 1 / ↑(2*(d+2) : Nat)

theorem price_pos (d : Nat) : 0 < price d := by
  unfold price
  positivity

theorem admissible (b d : Nat) : Feasible (net b d) 1 (fun _ => price d) := by
  refine ⟨fun _ _ => (price_pos d).le,?_⟩
  intro x P h
  have bound := (unit_weight (girth_lower b d)).2 x P h
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at bound
  rw [Finset.sum_const,nsmul_eq_mul,price,← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [one_mul])

theorem support_nonempty (b d : Nat) : (net b d).support.Nonempty := by
  rw [full_support]
  exact ⟨.inl false,Set.mem_univ _⟩

theorem attained (d : Nat) (hb : 1 ≤ b) :
    IsLeast {x : ℝ | ∃ w, Feasible (net b d) 1 w ∧
      x = ∑ e ∈ (net b d).edgeFinset, w e} (((b : ℝ)+1)/2) := by
  constructor
  · refine ⟨fun _ => price d,admissible b d,?_⟩
    rw [Finset.sum_const,nsmul_eq_mul,edgeFinset_card,
      ← Nat.card_eq_fintype_card (α := (net b d).edgeSet),price,← mul_div_assoc,mul_one]
    have eq : 2*(Nat.card (net b d).edgeSet : ℝ) =
        ((b : ℝ)+1) * ↑(2*(d+2) : Nat) := by
      exact_mod_cast (exact_even d hb).2.2
    symm
    apply (div_eq_iff (by positivity)).mpr
    linarith
  · rintro x ⟨w,ok,rfl⟩
    have low := planar_weight (drawing d hb) (support_nonempty b d)
      (by norm_num : (0 : ℝ) ≤ 1) ok
    rw [rank] at low
    linarith

theorem exact_cost (d : Nat) (hb : 1 ≤ b) :
    cost (net b d) = ((b : ℝ)+1)/2 := (attained d hb).csInf_eq

end

end Multiplicidad.Planar.Theta
