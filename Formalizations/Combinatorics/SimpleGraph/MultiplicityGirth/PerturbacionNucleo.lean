/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleoReal
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.Finite

/-!
# Perturbación de un punto factible que conserva las igualdades activas

En el programa de un núcleo se registran los subconjuntos de aristas de suma cero o uno en el punto x. Si una dirección h tiene suma cero en todos ellos, preserva cada igualdad activa del intervalo [0,1] y de los ciclos. Las demás restricciones, en número finito, admiten simultáneamente perturbaciones suficientemente pequeñas de ambos signos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba usa la finitud de la familia de coordenadas y de la lista de ciclos. No presupone independencia de las restricciones ni un mínimo no degenerado.

## Main results

* `slack`: Estabilidad de una sola desigualdad afín en un entorno de cero
* `feasible_near`: Las perturbaciones pequeñas permanecen en la región recortada
* `feasible_pair`: Existencia de dos puntos factibles simétricos con paso positivo
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open Filter Topology
open scoped Classical
noncomputable section

variable {E : Type} {A : Core E} {x h : E → ℝ}

def unitSets (x : E → ℝ) : Set (Finset E) := {C |
  (∑ e ∈ C, x e) = 0 ∨ (∑ e ∈ C, x e) = 1}

def Direction (x h : E → ℝ) : Prop := ∀ C ∈ unitSets x, (∑ e ∈ C, h e) = 0

theorem frozen (dir : Direction x h) (e : E) (eq : x e = 0 ∨ x e = 1) : h e = 0 := by
  simpa using dir {e} (by simpa [unitSets] using eq)

theorem slack {a b u v : ℝ} (le : a ≤ b) (tight : a = b → u = v) :
    ∀ᶠ t : ℝ in 𝓝 0, a+t*u ≤ b+t*v := by
  rcases le.eq_or_lt with eq|lt
  · have uv := tight eq
    simp [eq,uv]
  have ha : Continuous (fun t : ℝ => a+t*u) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hb : Continuous (fun t : ℝ => b+t*v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have core := Filter.Tendsto.eventually_lt
    (ha.tendsto 0) (hb.tendsto 0) (by simpa using lt)
  exact core.mono (fun _ z => z.le)

variable [Fintype E]

theorem feasible_near (hx : x ∈ box A) (dir : Direction x h) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • h ∈ box A := by
  have coord : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ x e+t*h e ∧ x e+t*h e ≤ 1 := by
    refine eventually_all.mpr fun e => ?_
    have lo := slack (u := 0) (v := h e) (hx.1.1 e)
      (fun z => (frozen dir e (Or.inl z.symm)).symm)
    have hi := slack (u := h e) (v := 0) (hx.2 e) (fun z => frozen dir e (Or.inr z))
    simpa using lo.and hi
  have cycle : ∀ᶠ t : ℝ in 𝓝 0, ∀ C ∈ A.cycles,
      1 ≤ ∑ e ∈ C, (x e+t*h e) := by
    refine (eventually_all_finset _).mpr fun C hc => ?_
    have z := slack (u := 0) (v := ∑ e ∈ C, h e) (hx.1.2 C hc)
      (fun eq => (dir C (Or.inr eq.symm)).symm)
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using z
  filter_upwards [coord,cycle] with t a b
  exact ⟨⟨fun e => (a e).1,b⟩,fun e => (a e).2⟩

theorem feasible_pair (hx : x ∈ box A) (dir : Direction x h) :
    ∃ t : ℝ, 0 < t ∧ x+t•h ∈ box A ∧ x-t•h ∈ box A := by
  have pos := feasible_near hx dir
  have back : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have both := pos.and (back.eventually pos)
  have right : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x+t•h ∈ box A ∧ x-t•h ∈ box A := by
    filter_upwards [both.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hs ht
    exact ⟨ht,hs.1,by simpa [neg_smul,sub_eq_add_neg] using hs.2⟩
  exact right.exists

end

end Multiplicidad.Nucleos
