/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EscalaSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SistoleRangoSeis

/-!
# Los tres vectores no nulos del código en rango dos

Se suman los pesos de tres palabras no nulas x, y y x+y. Cada coordenada aparece a lo sumo dos veces. En rango dos se obtiene 3d≤2m y se alcanza c₂=3/2 mediante theta. Junto al recuento ya hecho para rango tres resulta también c₃=2.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta es la suma de las tres longitudes del caso b=2 de Kennard, Wiemeler y Wilking en el código de incidencia, sin identificar un grafo cúbico concreto. Se usan grafos simples para la definición global del precio.

## Main results

* `triangle_weights`: Cada coordenada aparece como mucho en dos de las tres palabras
* `binary_three`: Un código de rango dos da tres palabras no nulas admisibles
* `two_lower`: Desigualdad de longitud en rango dos
* `two_exact`: Coste exacto en rango dos
* `three_exact`: Coste exacto en rango tres
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Longitudes Multiplicidad.Nucleos Multiplicidad.Sistole
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E} {w : E → Nat} {d m : Nat}

theorem triangle_weights (w : E → Nat) (x y : E → ZMod 2) :
    weight w x + weight w y + weight w (x+y) ≤ 2*cost w := by
  rw [weight_sum,weight_sum,weight_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    cost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ok : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0 := by decide
  by_cases a : x i = 0
  · simp [a,two_mul]
    split <;> omega
  by_cases b : y i = 0
  · simp [b,a,two_mul]
  simp [a,b,ok _ _ a b,two_mul]

theorem binary_three (state : Realizes G 2 d m w) : 3*d ≤ 2*m := by
  let _ : Fintype (Words G) := Fintype.ofFinite _
  let z : Words G := ⟨0,zero_valid G⟩
  have count : (Finset.univ : Finset (Words G)).card = 4 := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,state.1]
    decide
  have first : ∃ x : Words G, x ≠ z := by
    by_contra! h
    have low : (Finset.univ : Finset (Words G)) ⊆ {z} := fun x _ =>
      Finset.mem_singleton.mpr (h x)
    have t := Finset.card_le_card low
    rw [Finset.card_singleton,count] at t
    omega
  obtain ⟨x,nx⟩ := first
  have next : ∃ y : Words G, y ≠ x ∧ y ≠ z := by
    by_contra! h
    have low : (Finset.univ : Finset (Words G)) ⊆ {x,z} := by
      intro y _
      by_cases eq : y = x
      · exact Finset.mem_insert.mpr (Or.inl eq)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h y eq)))
    have t := Finset.card_le_card low
    rw [Finset.card_pair nx,count] at t
    omega
  obtain ⟨y,diff,ny⟩ := next
  have plus : Valid G (x.val + y.val) := (space G).add_mem x.property y.property
  have nz : x.val + y.val ≠ 0 := by
    intro eq
    exact diff (Subtype.ext ((eq_neg_of_add_eq_zero_left eq).trans (ZModModule.neg_eq_self _)).symm)
  have a := state.2.1 _ x.property (fun e => nx (Subtype.ext e))
  have b := state.2.1 _ y.property (fun e => ny (Subtype.ext e))
  have c := state.2.1 _ plus nz
  have hi := triangle_weights w x.val y.val
  rw [state.2.2] at hi
  omega

theorem two_lower (hd : 3 ≤ d) : 3*d ≤ 2*L 2 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,_⟩ := terminal_graph (by decide : 0 < 2) hd
  exact (binary_three s).trans (Nat.mul_le_mul_left 2 le)

theorem two_exact : c 2 = 3/2 := by
  have lo := (scaled_test (by decide : 0 < 2) 3 2).mpr (fun _ hd => two_lower hd)
  have hi := theta_upper (by decide : 0 < 2)
  norm_num at lo hi
  linarith

theorem three_exact : c 3 = 2 := by
  have hi := theta_upper (by decide : 0 < 3)
  norm_num at hi
  exact le_antisymm hi three_price

end

end Multiplicidad.KWW
