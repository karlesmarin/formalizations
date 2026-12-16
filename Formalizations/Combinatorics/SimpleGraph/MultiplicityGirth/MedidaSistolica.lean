/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DistanciaCodigo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MinimoCoste
public import Mathlib.Algebra.BigOperators.Field

/-!
# Sístole de masa unitaria y coste recíproco

Para rango b≥1 se considera el supremo de las cotas inferiores de longitud de los ciclos en grafos simples finitos conexos con pesos no negativos de suma uno. Cada cota es a lo sumo uno porque existe un ciclo. La normalización por la suma de pesos preserva la factibilidad y escala el umbral.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La definición usa un supremo. La existencia de un máximo sobre todos los grafos y la tabla de Kennard, Wiemeler y Wilking quedan aparte.

## Main results

* `has_cycle`: Todo grafo simple de primer Betti positivo contiene un ciclo
* `mass_lower`: El coste de al menos un ciclo acota por abajo la masa total
* `normalized`: Normalización de una métrica admisible de masa positiva
* `values_bound`: Toda cota unitaria de sístole en rango positivo es a lo sumo uno
-/

@[expose] public section

namespace Multiplicidad.Sistole

open SimpleGraph Multiplicidad.Betti Multiplicidad.Planar
open scoped ENat Classical
noncomputable section

def values (b : Nat) : Set ℝ := {t |
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V),
    H.Connected ∧ betti H = b ∧ ∃ w, Feasible H t w ∧ (∑ e ∈ H.edgeFinset, w e) = 1}

def systole (b : Nat) : ℝ := sSup (values b)

def c (b : Nat) : ℝ := (systole b)⁻¹

variable {V : Type} [Fintype V] {H : SimpleGraph V}
variable {w : Sym2 V → ℝ} {t : ℝ} {b : Nat}

theorem has_cycle (hb : 0 < betti H) : ∃ (u : V) (P : H.Walk u u), P.IsCycle := by
  obtain ⟨_,d,_,eq⟩ := Ciclos.parameters H hb
  have ne : ¬ H.IsAcyclic := by
    rw [← egirth_eq_top, ← eq]
    exact ENat.natCast_ne_top d
  obtain ⟨u,P,h,_⟩ := exists_egirth_eq_length.mpr ne
  exact ⟨u,P,h⟩

variable [DecidableEq V]

theorem mass_lower (hb : 0 < betti H) (hw : Feasible H t w) :
    t ≤ ∑ e ∈ H.edgeFinset, w e := by
  obtain ⟨u,P,h⟩ := has_cycle hb
  refine (hw.2 u P h).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro e he
    exact mem_edgeFinset.mpr (P.edges_subset_edgeSet (List.mem_toFinset.mp he))
  · exact fun e he _ => hw.1 e (mem_edgeFinset.mp he)

theorem normalized {m : ℝ} (hw : Feasible H t w)
    (mass : (∑ e ∈ H.edgeFinset, w e) = m) (pos : 0 < m) :
    Feasible H (t/m) (fun e => w e/m) ∧ (∑ e ∈ H.edgeFinset, w e/m) = 1 := by
  refine ⟨⟨fun e he => div_nonneg (hw.1 e he) pos.le,?_⟩,?_⟩
  · intro u P hp
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hw.2 u P hp) pos.le
  · rw [← Finset.sum_div,mass,div_self pos.ne']

theorem values_bound (hb : 0 < b) (h : t ∈ values b) : t ≤ 1 := by
  obtain ⟨W,fin,dec,J,_,rfl,u,hu,size⟩ := h
  exact (mass_lower hb hu).trans_eq size

theorem systole_upper (hb : 0 < b) (h : t ∈ values b) : t ≤ systole b :=
  le_csSup ⟨1,fun _ ht => values_bound hb ht⟩ h

end

end Multiplicidad.Sistole
