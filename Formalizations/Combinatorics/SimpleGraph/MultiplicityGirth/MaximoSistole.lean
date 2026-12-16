/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PrecioCatalogo

/-!
# El supremo de la sístole y el ínfimo del precio se alcanzan

Para cada rango positivo, sobre los grafos simples finitos y conexos, la sístole normalizada de masa uno tiene un máximo y el coste de longitud sistólica uno tiene un mínimo. El rango uno se identifica con un ciclo de longitud tres. En rango mayor se usa un representante de un núcleo óptimo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Los pesos son reales no negativos. No se afirma que cada grafo logre el óptimo global ni que todos los pesos deban ser positivos.

## Main results

* `catalog_as_cost`: El precio de cada núcleo es el coste de un grafo simple conexo del mismo rango
* `systole_max`: El supremo sistólico es un máximo para cada rango positivo
* `price_min`: El recíproco del máximo se alcanza en un grafo simple del rango indicado
-/

@[expose] public section

namespace Multiplicidad.Sistole

open SimpleGraph Multiplicidad.Betti Multiplicidad.Nucleos Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {b : Nat}

theorem catalog_as_cost (i : Catalog b) : price (family b i) ∈ prices b := by
  obtain ⟨V,fin,de,H,hc,r,_,hp,f,eq⟩ := family_model i
  refine ⟨V,fin,de,H,hc,r,?_⟩
  rw [eq,narrow_price (chain_saturated hp f) (chain_surj f),graph_price]

theorem systole_max (hb : 0 < b) : IsGreatest (values b) (systole b) := by
  refine ⟨?_,fun _ h => systole_upper hb h⟩
  by_cases two : 2 ≤ b
  · obtain ⟨i,hi⟩ := (catalog_minimum two).1
    change price (family b i) = c b at hi
    have mem := catalog_as_cost i
    rw [hi] at mem
    obtain ⟨V,fin,de,H,hc,r,eq⟩ := mem
    obtain ⟨w,ok,size⟩ := (Planar.cost_minimum H).1
    have n := normalized ok (size.symm.trans eq) (c_pos hb)
    rw [one_div,c,inv_inv] at n
    exact ⟨V,fin,de,H,hc,r,_,n⟩
  · have e : b = 1 := by omega
    subst b
    have z := one_c
    rw [c,inv_eq_one] at z
    have v := (unit_value hb (length_minimum hb 3).1).2
    rw [one_length (by decide)] at v
    rw [z]
    norm_num at v
    exact v

theorem price_min (hb : 0 < b) : IsLeast (prices b) (c b) := by
  obtain ⟨z,mem,high⟩ := unit_cost (systole_max hb).1 (systole_pos hb)
  rw [one_div,← c] at high
  have eq := le_antisymm high ((price_glb hb).1 mem)
  exact ⟨eq ▸ mem,(price_glb hb).1⟩

end

end Multiplicidad.Sistole
