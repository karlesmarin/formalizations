/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MedidaSistolica
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FormulaExtremal

/-!
# Cota sistólica para la longitud de un grafo de rango positivo

Tras identificar un vértice de cada componente y asignar longitud 1/m a las m aristas se prueba g/m≤s(b), donde s(b) es el supremo de la sístole en masa unitaria. Se demuestra 0<s(b)≤1 y se deduce m≥c_b g con c_b=1/s(b), también para la longitud mínima de los códigos de ciclos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota cubre grafos simples finitos inconexos con aislados y todo umbral natural g. No se usa la tabla de Kennard, Wiemeler y Wilking.

## Main results

* `unit_value`: Realización del umbral g/m en un grafo conexo de masa uno
* `systole_pos`: Positividad de la sístole suprema en rango positivo
* `systolic`: Cota de aristas del grafo a partir de cintura y rango
* `code_lower`: Cota sistólica para L_b(d)
-/

@[expose] public section

namespace Multiplicidad.Sistole

open SimpleGraph Multiplicidad.Betti Multiplicidad.Planar Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {b d m : Nat}

theorem unit_value (hb : 0 < b) (h : m ∈ Lengths b d) :
    0 < m ∧ (↑d / (m : ℝ)) ∈ values b := by
  obtain ⟨V,fin,H,conn,size,gir,edge⟩ := connected_size hb h
  let _ := conn.nonempty
  have pos := Nat.card_pos (α := V)
  have mp : 0 < m := by omega
  have many : 2 ≤ Nat.card V := by
    by_contra! hsmall
    have le := card_edgeFinset_le_card_choose_two (G := H)
    rw [edgeFinset_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,edge,
      show Nat.card V = 1 by omega, show Nat.choose 1 2 = 0 by decide] at le
    omega
  have r : betti H = b := by
    rw [connected_rank conn many,edge]
    omega
  have mass : (∑ _e ∈ H.edgeFinset, (1 : ℝ)) = m := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,edgeFinset_card,← Nat.card_eq_fintype_card,edge]
  exact ⟨mp,V,fin,inferInstance,H,conn,r,_,normalized (unit_weight gir) mass
    (by exact_mod_cast mp)⟩

theorem systole_pos (hb : 0 < b) : 0 < systole b := by
  obtain ⟨mp,h⟩ := unit_value hb (theta_member hb 4 0 (by decide))
  exact lt_of_lt_of_le (div_pos (by norm_num) (by exact_mod_cast mp)) (systole_upper hb h)

theorem systole_le_one (hb : 0 < b) : systole b ≤ 1 := by
  obtain ⟨_,h⟩ := unit_value hb (theta_member hb 4 0 (by decide))
  exact csSup_le ⟨_,h⟩ (fun _ z => values_bound hb z)

theorem c_pos (hb : 0 < b) : 0 < c b := inv_pos.mpr (systole_pos hb)

theorem size_lower (hb : 0 < b) (h : m ∈ Lengths b d) :
    c b * d ≤ (m : ℝ) := by
  obtain ⟨mp,hv⟩ := unit_value hb h
  rw [c, inv_mul_eq_div,div_le_iff₀ (systole_pos hb),mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast mp : (0 : ℝ) < m)).mp (systole_upper hb hv)

theorem systolic {V : Type} [Fintype V] {H : SimpleGraph V}
    (hb : 0 < betti H) (hg : (d : ℕ∞) ≤ H.egirth) :
    c (betti H) * d ≤ (Nat.card H.edgeSet : ℝ) :=
  size_lower hb ⟨V,inferInstance,H,rfl,hg,rfl⟩

theorem code_lower (hb : 0 < b) (d : Nat) :
    c b * d ≤ (L b d : ℝ) := size_lower hb (length_minimum hb d).1

end

end Multiplicidad.Sistole
