/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ArbolLongitud

/-!
# Fórmula exacta de L_b(d) mediante el número extremal de aristas

Para cada b≥1 y d natural, L_b(d) es b−1 más el menor orden positivo v con ex_d(v)≥v+b−1. Se comprueba que se alcanza el mínimo y que la equivalencia usa grafos simples finitos con cintura al menos d.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La demostración usa la identificación de componentes, el argumento del puente y la retención del árbol del manuscrito. No evalúa los valores atribuidos a Abajo y Diánez.

## Main results

* `order_member`: De cada orden admisible a una longitud realizable
* `minimal_order`: Existencia del mínimo de órdenes y su longitud
* `extremal_formula`: Fórmula extremal exacta para toda dimensión positiva
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open SimpleGraph
open scoped ENat Classical

variable {b d v : Nat}

def orders (b d : Nat) : Set Nat := { v | 1 ≤ v ∧ v+b-1 ≤ extremal d v }

theorem order_member (hb : 0 < b) (hv : v ∈ orders b d) : v+b-1 ∈ Lengths b d := by
  obtain ⟨W,fin,H,size,conn,gir,count⟩ := extreme_witness d hv.1
  have large := hv.2
  rw [← count,← size] at large
  rw [← size]
  exact span_plus conn gir large hb

theorem minimal_order (hb : 0 < b) (d : Nat) :
    ∃ v, IsLeast (orders b d) v ∧ L b d = b-1+v := by
  obtain ⟨V,fin,H,conn,size,gir,count⟩ := connected_size hb (length_minimum hb d).1
  let _ := conn.nonempty
  have pos := Nat.card_pos (α := V)
  have high := (extreme_size d (Nat.card V)).2 ⟨V,fin,H,rfl,gir,count⟩
  refine ⟨Nat.card V,⟨⟨pos,by omega⟩,?_⟩,by omega⟩
  intro w hw
  have low := (length_minimum hb d).2 (order_member hb hw)
  omega

theorem extremal_formula (hb : 0 < b) (d : Nat) :
    L b d = b-1+sInf {v : Nat | 1 ≤ v ∧ v+b-1 ≤ extremal d v} := by
  obtain ⟨v,hv,eq⟩ := minimal_order hb d
  change _ = _ + sInf (orders b d)
  rw [hv.csInf_eq]
  exact eq

end Multiplicidad.Longitudes
