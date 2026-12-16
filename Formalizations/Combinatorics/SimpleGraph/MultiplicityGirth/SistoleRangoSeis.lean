/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EscisionCubica
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ReduccionSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CicloCorto
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SistoleCubica
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CriterioSistole

/-!
# Cota sistólica de Kennard, Wiemeler y Wilking en rango seis

Se parte de un grafo simple de longitud mínima en el rango requerido. La reducción cúbica mantiene la cota de distancia sin aumentar la masa, o bien encuentra antes un lazo o un par de aristas paralelas. El rango tres da 2d y c₃≥2. El rango seis da 3d y por el criterio entero se concluye s(6)≤1/3 sin hipótesis externas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Especialización del teorema B de Kennard, Wiemeler y Wilking con la variante de ciclos cortos autorizada. Prueba sólo la cota superior de s(6), sin afirmar aquí el caso de igualdad ni los demás valores de la tabla.

## Main results

* `terminal_graph`: Representante de rango dado y masa a lo sumo la longitud mínima en uno de los dos casos terminales
* `three_lower`: La longitud mínima de rango tres es al menos el doble de la distancia
* `three_price`: El coste sistólico de rango tres es al menos dos
* `six_lower`: La longitud mínima de rango seis es al menos el triple de la distancia
* `six_bound`: La sístole óptima de rango seis es a lo sumo un tercio
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole Multiplicidad.Nucleos
open Multiplicidad.Longitudes Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {b d : Nat}

theorem terminal_graph (hb : 0 < b) (hd : 3 ≤ d) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Multi V E) (w : E → Nat) (m : Nat),
      m ≤ L b d ∧ Realizes G b d m w ∧ (Simple G → Cubic G) := by
  obtain ⟨W,fin,H,r,gir,size⟩ := (length_minimum hb d).1
  have pos : 0 < betti H := by omega
  have state := listed_realizes H pos ((graph_unit H pos d).mpr gir)
  have mass : cost (fun _ : H.edgeSet => (1 : Nat)) = L b d := by
    rw [cost,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      ← Nat.card_eq_fintype_card,size]
  rw [r,mass] at state
  obtain ⟨F,finF,J,y,m,le,h,ok⟩ := dense_reduction state (by omega)
  obtain ⟨V,E,finV,finE,G,w,s,done⟩ := cubic_reduction hb h ok
  exact ⟨V,E,finV,finE,G,w,m,le,s,done⟩

theorem three_lower (hd : 3 ≤ d) : 2*d ≤ L 3 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,done⟩ := terminal_graph (by decide : 0 < 3) hd
  refine le_trans ?_ le
  by_cases hs : Simple G
  · exact cubic_three hs (done hs) s hd
  exact short_three hs s hd

theorem three_price : 2 ≤ c 3 := by
  simpa using (price_test (by decide : 0 < 3) 2).mpr (fun _ hd => three_lower hd)

theorem six_lower (hd : 3 ≤ d) : 3*d ≤ L 6 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,done⟩ := terminal_graph (by decide : 0 < 6) hd
  refine le_trans ?_ le
  by_cases hs : Simple G
  · exact cubic_six three_price hs (done hs) s hd
  exact short_six three_price hs s hd

theorem six_bound : systole 6 ≤ 1/3 :=
  six_test.mpr (fun _ hd => six_lower hd)

end

end Multiplicidad.KWW
