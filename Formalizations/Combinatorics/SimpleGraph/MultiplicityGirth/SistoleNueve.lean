/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TablaDieciseisInicio
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SistoleSiete
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TestigoBipartito

/-!
# Cierre del precio sistólico en rango nueve

La cobertura de dieciséis vértices impone 4d a los grafos cúbicos simples sin triángulos con dieciséis vértices activos. Las componentes separadas y los triángulos se tratan sin enumeración. En presencia de lazos o paralelas se combina el coste de la palabra corta con el resultado del rango siete. Por el testigo K₄,₄ se alcanza el valor cuatro.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cobertura finita sustituye la reducción a casos topológicos del rango nueve de Kennard, Wiemeler y Wilking. No se clasifica la igualdad ni se presupone una lista externa completa de grafos.

## Main results

* `sixteen_bound`: La tabla de dieciséis vértices da la cota cuatro.
* `nine_lower`: Cota para todas las distancias naturales d ≥ 3.
* `nine_exact`: Precio sistólico exacto del rango nueve.
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Longitudes Multiplicidad.Sistole Multiplicidad.Nucleos
open Multiplicidad.TablaCubica
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {w : E → Nat}
variable {d : Nat}

theorem sixteen_bound (hs : Simple G) (cub : Cubic G) (tri : TriangleFree G)
    (size : (active G).card = 16) (hw : Distance G d w) : 4*d ≤ cost w := by
  have num := cubic_total hs cub
  let _ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)).1
  have p24 := leaf_table hs hw checknivelDieciseis24
  have p23 := lift_table hs cub tri size (by decide) p24 checknivelDieciseis23
  have p22 := lift_table hs cub tri size (by decide) p23 checknivelDieciseis22
  have p21 := lift_table hs cub tri size (by decide) p22 checknivelDieciseis21
  have p20 := lift_table hs cub tri size (by decide) p21 checknivelDieciseis20
  have p19 := lift_table hs cub tri size (by decide) p20 checknivelDieciseis19
  have p18 := lift_table hs cub tri size (by decide) p19 checknivelDieciseis18
  have p17 := lift_table hs cub tri size (by decide) p18 checknivelDieciseis17
  have p16 := lift_table hs cub tri size (by decide) p17 checknivelDieciseis16
  have p15 := lift_table hs cub tri size (by decide) p16 checknivelDieciseis15
  have p14 := lift_table hs cub tri size (by decide) p15 checknivelDieciseis14
  have p13 := lift_table hs cub tri size (by decide) p14 checknivelDieciseis13
  have p12 := lift_table hs cub tri size (by decide) p13 checknivelDieciseis12
  have p11 := lift_table hs cub tri size (by decide) p12 checknivelDieciseis11
  have p10 := lift_table hs cub tri size (by decide) p11 checknivelDieciseis10
  have p9 := lift_table hs cub tri size (by decide) p10 checknivelDieciseis9
  have p8 := lift_table hs cub tri size (by decide) p9 checknivelDieciseis8
  have p7 := lift_table hs cub tri size (by decide) p8 checknivelDieciseis7
  have p6 := lift_table hs cub tri size (by decide) p7 checknivelDieciseis6
  have p5 := lift_table hs cub tri size (by decide) p6 checknivelDieciseis5
  have p4 := lift_table hs cub tri size (by decide) p5 checknivelDieciseis4
  have p3 := lift_table hs cub tri size (by decide) p4 checknivelDieciseis3
  have p2 := lift_table hs cub tri size (by decide) p3 checknivelDieciseis2
  have p1 := lift_table hs cub tri size (by decide) p2 checknivelDieciseis1
  have p0 := lift_table hs cub tri size (by decide) p1 checknivelDieciseis0
  simpa only [one_mul] using root_table (by omega) p0 0 (by decide +kernel) (by decide +kernel)

theorem nine_lower (hd : 3 ≤ d) : 4*d ≤ L 9 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,done⟩ := terminal_graph (by decide : 0 < 9) hd
  by_cases hs : Simple G
  · have cub := done hs
    by_cases tri : TriangleFree G
    · have bound := (dense_size hs s.1 (by decide) cub.dense).1
      by_cases size : (active G).card = 16
      · have low := sixteen_bound hs cub tri size s.2.1
        rw [s.2.2] at low
        omega
      exact (small_cubic_support hs cub s hd (by omega)).trans le
    exact (triangle_nine hs s hd tri).trans le
  have hc : (↑(10 : Nat) : ℝ) ≤ (↑(3 : Nat) : ℝ)*c 7 := by norm_num [seven_exact]
  have low := scaled_short hs s hd (by decide) (by decide) hc
  omega

theorem nine_price : 4 ≤ c 9 := by
  have lo := (scaled_test (by decide : 0 < 9) 4 1).mpr
    (fun _ hd => by simpa only [one_mul] using nine_lower hd)
  simpa using lo

theorem nine_exact : c 9 = 4 :=
  le_antisymm complete44_upper nine_price

end

end Multiplicidad.KWW
