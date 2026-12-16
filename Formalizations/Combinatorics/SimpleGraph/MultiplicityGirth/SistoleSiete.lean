/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TablaDoce
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PrecioCobertura
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PartirCubica
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TestigoF14

/-!
# Cierre del precio sistólico en rango siete

La tabla de doce vértices cubre los grafos cúbicos simples sin triángulos con doce vértices activos. Las componentes separadas, los triángulos, los lazos y las aristas paralelas se tratan mediante las desigualdades previas en los rangos cinco y seis. El coste mínimo de distancia natural d ≥ 3 en rango siete satisface 10d ≤ 3L₇(d). La equivalencia de precios y el testigo F14 dan c₇ = 10/3.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cobertura finita sustituye la clasificación topológica usada para esta cota en Kennard, Wiemeler y Wilking. No se clasifica la igualdad ni se presupone una lista externa completa de grafos.

## Main results

* `twelve_bound`: La tabla de doce vértices da la cota 10/3.
* `seven_lower`: Cota para todas las distancias naturales d ≥ 3.
* `seven_exact`: Precio sistólico exacto del rango siete.
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Longitudes Multiplicidad.Sistole Multiplicidad.Nucleos
open Multiplicidad.TablaCubica
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {w : E → Nat}
variable {d : Nat}

theorem twelve_bound (hs : Simple G) (cub : Cubic G) (tri : TriangleFree G)
    (size : (active G).card = 12) (hw : Distance G d w) : 10*d ≤ 3*cost w := by
  have num := cubic_total hs cub
  let _ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)).1
  have p18 := leaf_table hs hw checknivelDoce18
  have p17 := lift_table hs cub tri size (by decide) p18 checknivelDoce17
  have p16 := lift_table hs cub tri size (by decide) p17 checknivelDoce16
  have p15 := lift_table hs cub tri size (by decide) p16 checknivelDoce15
  have p14 := lift_table hs cub tri size (by decide) p15 checknivelDoce14
  have p13 := lift_table hs cub tri size (by decide) p14 checknivelDoce13
  have p12 := lift_table hs cub tri size (by decide) p13 checknivelDoce12
  have p11 := lift_table hs cub tri size (by decide) p12 checknivelDoce11
  have p10 := lift_table hs cub tri size (by decide) p11 checknivelDoce10
  have p9 := lift_table hs cub tri size (by decide) p10 checknivelDoce9
  have p8 := lift_table hs cub tri size (by decide) p9 checknivelDoce8
  have p7 := lift_table hs cub tri size (by decide) p8 checknivelDoce7
  have p6 := lift_table hs cub tri size (by decide) p7 checknivelDoce6
  have p5 := lift_table hs cub tri size (by decide) p6 checknivelDoce5
  have p4 := lift_table hs cub tri size (by decide) p5 checknivelDoce4
  have p3 := lift_table hs cub tri size (by decide) p4 checknivelDoce3
  have p2 := lift_table hs cub tri size (by decide) p3 checknivelDoce2
  have p1 := lift_table hs cub tri size (by decide) p2 checknivelDoce1
  have p0 := lift_table hs cub tri size (by decide) p1 checknivelDoce0
  exact root_table (by omega) p0 0 (by decide +kernel) (by decide +kernel)

theorem seven_lower (hd : 3 ≤ d) : 10*d ≤ 3*L 7 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,done⟩ := terminal_graph (by decide : 0 < 7) hd
  by_cases hs : Simple G
  · have cub := done hs
    by_cases tri : TriangleFree G
    · have bound := (dense_size hs s.1 (by decide) cub.dense).1
      by_cases size : (active G).card = 12
      · have low := twelve_bound hs cub tri size s.2.1
        rw [s.2.2] at low
        omega
      have low := small_cubic_support hs cub s hd (by omega)
      omega
    have low := triangle_seven hs s hd tri
    omega
  have hc : (↑(8 : Nat) : ℝ) ≤ (↑(3 : Nat) : ℝ)*c 5 := by norm_num [five_exact]
  have low := scaled_short hs s hd (by decide) (by decide) hc
  omega

theorem seven_exact : c 7 = 10/3 := by
  refine le_antisymm fourteen_upper ?_
  have lo := (scaled_test (by decide : 0 < 7) 10 3).mpr (fun _ hd => seven_lower hd)
  norm_num at lo
  linarith

end

end Multiplicidad.KWW
