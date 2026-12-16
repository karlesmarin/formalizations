/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PerturbacionNucleo
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Una solución extrema del programa de un núcleo

La cara de puntos de coste mínimo dentro del cubo cerrado es compacta y no vacía. El lema de Krein y Milman de Mathlib da un punto extremo de esa cara. Si una dirección conserva las ecuaciones de suma cero o uno, el punto es el centro de dos perturbaciones factibles de coste medio mínimo. Ambas son óptimas y la extremalidad anula la dirección.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. El único uso de compacidad se hace sobre un espacio finito de pesos reales. El paso a coordenadas racionales se trata por separado.

## Main results

* `face_compact`: Compacidad de la cara de coste mínimo
* `extreme_minimum`: Existencia de un minimizador extremo
* `unique_direction`: El sistema homogéneo de ecuaciones de suma cero o uno tiene núcleo trivial
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical
noncomputable section

variable {E : Type} [Fintype E] {A : Core E} {x h : E → ℝ}

def minimumFace (A : Core E) : Set (E → ℝ) :=
  box A ∩ {y | cost y = price A}

theorem face_nonempty (A : Core E) : (minimumFace A).Nonempty := by
  obtain ⟨y,hy,eq⟩ := (real_minimum A).1
  exact ⟨y,hy,eq⟩

theorem face_compact (A : Core E) : IsCompact (minimumFace A) := by
  apply (real_compact A).inter_right
  exact isClosed_eq (real_continuous Finset.univ) continuous_const

theorem extreme_minimum (A : Core E) : ((minimumFace A).extremePoints ℝ).Nonempty :=
  (face_compact A).extremePoints_nonempty (face_nonempty A)

theorem cost_pair (x z : E → ℝ) : cost (x+z) + cost (x-z) = cost x + cost x := by
  unfold cost
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem unique_direction (hx : x ∈ (minimumFace A).extremePoints ℝ)
    (dir : Direction x h) : h = 0 := by
  obtain ⟨t,ht,plus,minus⟩ := feasible_pair hx.1.1 dir
  have high := cost_pair x (t • h)
  have ex : cost x = price A := hx.1.2
  have lp := (real_minimum A).2 _ plus.1
  have lm := (real_minimum A).2 _ minus.1
  have p : x+t•h ∈ minimumFace A := ⟨plus,show cost (x+t•h) = price A by linarith⟩
  have m : x-t•h ∈ minimumFace A := ⟨minus,show cost (x-t•h) = price A by linarith⟩
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have eq := hx.2 p m (mem_openSegment_add_sub (𝕜 := ℝ) x (t • h))
  have hz : t • h = 0 := add_left_cancel (show x+t•h = x+0 by rw [eq,add_zero])
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

end

end Multiplicidad.Nucleos
