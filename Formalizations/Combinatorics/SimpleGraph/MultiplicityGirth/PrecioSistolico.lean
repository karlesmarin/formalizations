/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MasaUnitaria

/-!
# El coste sistólico es el ínfimo de los costes de los grafos conexos

Se identifica el recíproco del supremo de sístoles de masa uno con el ínfimo del precio de las asignaciones de longitud que exigen uno en cada ciclo. Ambos problemas se consideran en grafos simples finitos conexos de rango positivo dado. En cada grafo individual se usa la existencia del mínimo de MinimoCoste.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La igualdad se prueba para la familia de todos los grafos simples conexos. El paso a una familia finita de multigrafos reducidos queda aparte.

## Main results

* `cost_upper`: El coste de un grafo conexo individual acota c_b por arriba
* `price_lower_bound`: Toda cota inferior de los costes es a lo sumo c_b
* `price_glb`: c_b es el ínfimo de los costes individuales
-/

@[expose] public section

namespace Multiplicidad.Sistole

open SimpleGraph Multiplicidad.Betti Multiplicidad.Planar Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

def prices (b : Nat) : Set ℝ := {p |
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V),
    H.Connected ∧ betti H = b ∧ cost H = p}

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
variable {b : Nat} {p t : ℝ}

theorem cost_upper (hc : H.Connected) (hb : 0 < betti H) : c (betti H) ≤ cost H := by
  obtain ⟨w,hw,eq⟩ := (cost_minimum H).1
  have pos := zero_lt_one.trans_le ((mass_lower hb hw).trans_eq eq.symm)
  have st : 1 / cost H ≤ systole (betti H) :=
    systole_upper hb ⟨V,inferInstance,inferInstance,H,hc,rfl,_,normalized hw eq.symm pos⟩
  rw [c,← one_div,div_le_iff₀ (systole_pos hb),mul_comm]
  exact (div_le_iff₀ pos).mp st

theorem unit_cost (h : t ∈ values b) (ht : 0 < t) :
    ∃ p ∈ prices b, p ≤ 1 / t := by
  obtain ⟨W,fin,dec,J,conn,r,w,hw,mass⟩ := h
  have fit : Feasible J 1 (fun e => w e/t) := by
    refine ⟨fun e he => div_nonneg (hw.1 e he) ht.le,?_⟩
    intro u P hp
    rw [← Finset.sum_div,le_div_iff₀ ht,one_mul]
    exact hw.2 u P hp
  refine ⟨cost J,⟨W,fin,dec,J,conn,r,rfl⟩,(cost_minimum J).2 ?_⟩
  refine ⟨_,fit,?_⟩
  rw [← Finset.sum_div,mass]

theorem price_lower_bound (hb : 0 < b) (h : p ∈ lowerBounds (prices b)) : p ≤ c b := by
  by_cases hp : 0 < p
  · have all (r : ℝ) (hr : r ∈ values b) : r ≤ 1 / p := by
      by_cases pos : 0 < r
      · obtain ⟨z,hz,high⟩ := unit_cost hr pos
        rw [le_div_iff₀ hp,mul_comm]
        exact (le_div_iff₀ pos).mp ((h hz).trans high)
      exact (le_of_not_gt pos).trans (div_nonneg zero_le_one hp.le)
    obtain ⟨_,v⟩ := unit_value hb (theta_member hb 4 0 (by decide))
    have top : systole b ≤ 1 / p := csSup_le ⟨_,v⟩ all
    rw [c,← one_div,le_div_iff₀ (systole_pos hb),mul_comm]
    exact (le_div_iff₀ hp).mp top
  exact (le_of_not_gt hp).trans (c_pos hb).le

theorem price_glb (hb : 0 < b) : IsGLB (prices b) (c b) := by
  refine ⟨?_,fun _ h => price_lower_bound hb h⟩
  rintro p ⟨W,fin,dec,J,hc,rfl,rfl⟩
  exact cost_upper hc hb

theorem price_inf (hb : 0 < b) : c b = sInf (prices b) := by
  obtain ⟨_,v⟩ := unit_value hb (theta_member hb 4 0 (by decide))
  obtain ⟨W,fin,dec,J,conn,r,_⟩ := v
  have ne : (prices b).Nonempty := ⟨_,W,fin,dec,J,conn,r,rfl⟩
  have h := price_glb hb
  exact le_antisymm (le_csInf ne (fun _ z => h.1 z))
    (h.2 (fun _ z => csInf_le ⟨_,h.1⟩ z))

end

end Multiplicidad.Sistole
