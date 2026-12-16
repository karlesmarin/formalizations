/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DistanciaCodigo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FormulaExtremal

/-!
# Longitud mínima genuina de un código de ciclos

Para códigos binarios definidos como núcleos de incidencia se demuestra que pedir dimensión b y distancia mínima al menos d equivale a pedir primer Betti b y cintura al menos d al grafo. El número de columnas es el de aristas del grafo. Para cada b≥1 se alcanza el mínimo y se recupera la fórmula mediante ex_d(v).

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La familia se restringe a códigos de ciclos de grafos simples finitos. No se afirma la misma fórmula para códigos lineales arbitrarios.

## Main results

* `lengths_eq`: Igualdad entre los conjuntos de longitudes de grafos y de códigos
* `code_minimum`: L_b(d) se alcanza como mínimo de los códigos de ciclos
* `code_extremal_formula`: Caracterización de la longitud mínima por una extremal de grafos
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Longitudes Module
open scoped ENat Classical
noncomputable section

def codeLengths (b d : Nat) : Set Nat := {m |
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V),
    finrank (ZMod 2) (code H) = b ∧ (∀ n ∈ distances H, d ≤ n) ∧ Nat.card H.edgeSet = m}

theorem lengths_eq (b d : Nat) : codeLengths b d = Lengths b d := by
  ext m
  constructor
  · rintro ⟨V,fin,de,H,r,gir,size⟩
    exact ⟨V,fin,H,(dimension H).symm.trans r,(distance_iff H d).mpr gir,size⟩
  · rintro ⟨V,fin,H,r,gir,size⟩
    exact ⟨V,fin,inferInstance,H,(dimension H).trans r,(distance_iff H d).mp gir,size⟩

variable {b : Nat}

theorem code_minimum (hb : 0 < b) (d : Nat) :
    IsLeast (codeLengths b d) (L b d) := by
  rw [lengths_eq]
  exact length_minimum hb d

theorem code_extremal_formula (hb : 0 < b) (d : Nat) :
    IsLeast (codeLengths b d)
      (b-1+sInf {v : Nat | 1 ≤ v ∧ v+b-1 ≤ extremal d v}) := by
  rw [← extremal_formula hb d]
  exact code_minimum hb d

end

end Multiplicidad.Ciclos
