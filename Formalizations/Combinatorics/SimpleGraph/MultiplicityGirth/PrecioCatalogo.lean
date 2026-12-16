/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RealizarLongitud
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PendienteMinima
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TechoCodigo

/-!
# El coste sistólico es el mínimo de los precios racionales de los núcleos

Para b≥2 se identifica c_b con la menor pendiente del catálogo finito. Para la desigualdad inferior se realiza en un grafo simple el triple de un óptimo entero en escala racional, con lo que la distancia es al menos tres. La desigualdad recíproca viene de un representante del catálogo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cada modelo proviene de un grafo de rango b y las restricciones reducidas se indexan por los soportes de sus ciclos. No se presupone la existencia de pesos óptimos ni un catálogo externo.

## Main results

* `catalog_lower_bound`: La pendiente del catálogo es una cota inferior de todos los costes de grafos
* `catalog_slope`: Identificación de la pendiente racional con el recíproco sistólico
* `catalog_minimum`: El catálogo finito alcanza el coste sistólico en todo rango b≥2
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Longitudes Multiplicidad.Subdivision
open scoped ENat Classical
noncomputable section

variable {b p s : Nat}

theorem catalog_lower_bound (hb : 2 ≤ b) (P : Prices (family b) p s) :
    (s : ℝ) / p ∈ lowerBounds (Sistole.prices b) := by
  let _ := catalog_nonempty hb
  rintro z ⟨V,fin,de,H,_,r,rfl⟩
  have pos : 0 < betti H := by omega
  obtain ⟨q,x,hx,eq⟩ := scaled_minimum (graphCore H pos)
  have valid := realize_weights pos (show 3 ≤ q*3 by have := hx.1; omega) (fits_scale hx.2.1 3)
  rw [r] at valid
  have lo := (length_minimum (by omega : 0 < b) _).2 valid
  have cm : cost (fun e => x e*3) = cost x*3 := by
    unfold cost
    rw [Finset.sum_mul]
  rw [cm] at lo
  have low := (scaled_error P (q*3)).1.trans (Nat.mul_le_mul_left p ((reduced_lower hb _).trans lo))
  rw [← Nat.mul_assoc,← Nat.mul_assoc p] at low
  have cross := Nat.le_of_mul_le_mul_right low (by decide : 0 < 3)
  rw [← graph_price H pos,eq,div_le_div_iff₀ (by exact_mod_cast P.pos)
    (by exact_mod_cast hx.1),mul_comm _ (p : ℝ)]
  exact_mod_cast cross

theorem catalog_slope (hb : 2 ≤ b) (P : Prices (family b) p s) :
    Sistole.c b = (s : ℝ) / p := by
  obtain ⟨i,hi⟩ := (price_witness P).1
  change price (family b i) = (s : ℝ) / p at hi
  exact le_antisymm ((catalog_cost i).trans_eq hi)
    (Sistole.price_lower_bound (by omega) (catalog_lower_bound hb P))

theorem catalog_minimum (hb : 2 ≤ b) :
    IsLeast (Set.range fun i => price (family b i)) (Sistole.c b) := by
  let _ := catalog_nonempty hb
  obtain ⟨p,s,⟨P⟩⟩ := prices_exist (family b)
  rw [catalog_slope hb P]
  exact price_witness P

end

end Multiplicidad.Nucleos
