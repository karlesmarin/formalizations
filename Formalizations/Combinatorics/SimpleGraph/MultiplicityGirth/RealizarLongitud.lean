/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SubdividirPeso
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BosqueCeros
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EtiquetasCodigo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudReducida

/-!
# Realización gráfica de cada asignación entera de distancia al menos tres

Se contraen las aristas de peso cero y se subdividen las de peso mayor que uno hasta obtener pesos unitarios. La condición d≥3 excluye entonces lazos y paralelas. El rango, la cota de distancia y la masa total se conservan. Por tanto, en cada rango b≥2 y para toda distancia d≥3, el mínimo obtenido en el catálogo finito coincide con L_b(d).

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba realiza pesos enteros de un grafo simple de rango positivo y los de toda entrada del catálogo tras levantar pesos por una sección. No se afirma que con d menor que tres se recupere un grafo simple.

## Main results

* `positive_length`: Terminación de la subdivisión de todos los pesos positivos
* `integer_length`: Composición de contracción y subdivisión
* `realize_weights`: Realización gráfica de un sistema de pesos enteros
* `realize_entry`: Realización entera de una entrada reducida del catálogo
* `catalog_eq_length`: Igualdad exacta entre el mínimo entero finito y L_b(d)
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Betti Multiplicidad.Nucleos Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {b d m : Nat}

theorem positive_length {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {w : E → Nat}
    (hd : 3 ≤ d) (state : Realizes G b d m w) (pos : ∀ a, 0 < w a) :
    m ∈ Lengths b d := by
  by_cases ones : ∀ e, w e = 1
  · exact unit_recover hd state ones
  push Not at ones
  obtain ⟨e,he⟩ := ones
  have big : 2 ≤ w e := by have := pos e; omega
  exact positive_length hd (split_state state big) (split_positive big pos)
termination_by m - Nat.card E
decreasing_by exact split_drop state pos big

theorem integer_length {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {w : E → Nat}
    (hd : 3 ≤ d) (state : Realizes G b d m w) : m ∈ Lengths b d := by
  obtain ⟨F,fin,J,y,st,pos⟩ := positive_form (by omega : 0 < d) state
  exact positive_length hd st pos

theorem realize_weights {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {w : H.edgeSet → Nat} (hb : 0 < betti H) (hd : 3 ≤ d)
    (hw : Fits (graphCore H hb) d w) : cost w ∈ Lengths (betti H) d :=
  integer_length hd (listed_realizes H hb hw)

theorem realize_entry (i : Catalog b) {y : Column i → Nat} (hd : 3 ≤ d)
    (hy : Fits (family b i) d y) : cost y ∈ Lengths b d := by
  obtain ⟨V,fin,dec,H,_,r,_,hp,f,eq⟩ := family_model i
  rw [eq] at hy
  obtain ⟨x,hx,costeq⟩ := lift_fits (chain_saturated hp f) (chain_surj f) hy
  have h := realize_weights hp hd hx
  rwa [r,costeq] at h

theorem catalog_eq_length (hb : 2 ≤ b) (hd : 3 ≤ d) :
    let _ := catalog_nonempty hb
    optimum (family b) d = L b d := by
  let _ := catalog_nonempty hb
  refine le_antisymm (reduced_lower hb d) ?_
  obtain ⟨i,y,h,eq⟩ := attains (family b) d
  exact ((length_minimum (by omega : 0 < b) d).2 (realize_entry i hd h)).trans_eq eq

end

end Multiplicidad.Subdivision
