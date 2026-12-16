/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CatalogoNucleos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PreciosGrafo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MinimoSinPuentes
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PrecioSistolico
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MinimoNucleos
public import Mathlib.Data.Fintype.EquivFin

/-!
# Todo código mínimo de rango al menos dos admite una longitud en el catálogo finito

Para cada b≥2 y toda distancia natural d se elige un minimizador conexo sin puentes, se numeran sus cadenas y se suman los pesos unitarios. Se obtiene en el catálogo un vector de coste exactamente L_b(d). El mínimo entero del catálogo es por tanto a lo sumo L_b(d). En el problema real todo precio individual del catálogo es al menos c_b.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Es la dirección de compresión de la prueba de periodicidad. La igualdad de mínimos enteros requiere todavía realizar las asignaciones enteras admitiendo ceros, para d≥3.

## Main results

* `compressed`: Representación de un minimizador gráfico por una entrada del catálogo
* `catalog_nonempty`: Existencia de al menos una entrada para todo rango desde dos
* `reduced_lower`: El programa entero reducido acota inferiormente L_b(d)
* `catalog_cost`: Ningún precio del catálogo baja del coste sistólico
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Ciclos Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {b d : Nat}

theorem compressed (hb : 2 ≤ b) (d : Nat) :
    ∃ (i : Catalog b) (y : Column i → Nat), Fits (family b i) d y ∧ cost y = L b d := by
  obtain ⟨V,fin,G,conn,r,gir,size,free⟩ := bridgeless_optimum (by omega : 0 < b) d
  let _ := Fintype.ofSurjective _ (chain_onto G)
  let n := Fintype.card (Chain G)
  let f : Chain G ≃ Fin n := Fintype.equivFin _
  have small : n ≤ 3*b-3 := by
    have low := chain_count conn (by omega) free
    rwa [Nat.card_eq_fintype_card,r] at low
  have hp : 0 < betti G := by omega
  let A := narrow (graphCore G hp) (f ∘ chain)
  have model : Model b A := ⟨V,fin,inferInstance,G,conn,r,free,hp,f,rfl⟩
  let x : G.edgeSet → Nat := fun _ => 1
  refine ⟨entry small model, bundle (f ∘ chain) x,?_,?_⟩
  · rw [entry_eq]
    exact (bundle_fits (chain_saturated hp f)).mpr ((graph_unit G hp d).mpr gir)
  · rw [bundle_cost]
    unfold cost x
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,← Nat.card_eq_fintype_card,size]

theorem catalog_nonempty (hb : 2 ≤ b) : Nonempty (Catalog b) := by
  obtain ⟨i,_⟩ := compressed hb 3
  exact ⟨i⟩

theorem reduced_lower (hb : 2 ≤ b) (d : Nat) :
    let _ := catalog_nonempty hb
    optimum (family b) d ≤ L b d := by
  let _ := catalog_nonempty hb
  obtain ⟨i,y,h,eq⟩ := compressed hb d
  exact (least (family b) h).trans_eq eq

theorem catalog_cost (i : Catalog b) : Sistole.c b ≤ price (family b i) := by
  obtain ⟨V,fin,dec,G,hc,r,_,hp,f,eq⟩ := family_model i
  rw [eq,narrow_price (chain_saturated hp f) (chain_surj f),graph_price]
  have low := Sistole.cost_upper hc hp
  rwa [r] at low

end

end Multiplicidad.Nucleos
