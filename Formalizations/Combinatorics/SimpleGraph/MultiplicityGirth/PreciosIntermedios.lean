/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PrecioDosTres
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecurrenciaSistole

/-!
# Cotas de longitud y coste en los rangos cuatro, cinco y ocho

Se aplican las recurrencias de Kennard, Wiemeler y Wilking a las longitudes mínimas en los rangos cuatro, cinco y ocho. Se obtienen respectivamente los costes inferiores 9/4, 8/3 y 7/2. En rango cuatro el ejemplo de K₃,₃ ya verificado aporta la igualdad.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La reducción de cada testigo usa la variante autorizada del ciclo corto y la escisión cúbica. No se suponen las cotas de los rangos siete o nueve. Las igualdades de cinco y ocho requieren además los testigos de la fuente.

## Main results

* `four_lower`: Cota 9d≤4L₄(d)
* `four_exact`: Coste exacto c₄=9/4
* `five_lower`: Cota 8d≤3L₅(d)
* `five_price`: Precio inferior en rango cinco
* `eight_lower`: Cota 7d≤2L₈(d)
* `eight_price`: Precio inferior en rango ocho
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Longitudes Multiplicidad.Sistole
open scoped Classical
noncomputable section

variable {d : Nat}

theorem four_lower (hd : 3 ≤ d) : 9*d ≤ 4*L 4 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,done⟩ := terminal_graph (by decide : 0 < 4) hd
  have hc : (↑(3 : Nat) : ℝ) ≤ (↑(2 : Nat) : ℝ)*c 2 := by norm_num [two_exact]
  by_cases hs : Simple G
  · have low := star_recursion hs (done hs) s hd (by decide) (by decide) hc
    omega
  have low := scaled_short hs s hd (by decide) (by decide) hc
  omega

theorem four_exact : c 4 = 9/4 := by
  have lo := (scaled_test (by decide : 0 < 4) 9 4).mpr (fun _ hd => four_lower hd)
  have hi := comparison_upper 0
  norm_num at lo hi
  linarith

theorem five_lower (hd : 3 ≤ d) : 8*d ≤ 3*L 5 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,done⟩ := terminal_graph (by decide : 0 < 5) hd
  have hc : (↑(2 : Nat) : ℝ) ≤ (↑(1 : Nat) : ℝ)*c 3 := by norm_num [three_exact]
  by_cases hs : Simple G
  · have low := star_recursion hs (done hs) s hd (by decide) (by decide) hc
    omega
  have low := scaled_short hs s hd (by decide) (by decide) hc
  omega

theorem five_price : 8/3 ≤ c 5 := by
  have lo := (scaled_test (by decide : 0 < 5) 8 3).mpr (fun _ hd => five_lower hd)
  norm_num at lo
  linarith

theorem eight_lower (hd : 3 ≤ d) : 7*d ≤ 2*L 8 d := by
  obtain ⟨V,E,finV,finE,G,w,m,le,s,done⟩ := terminal_graph (by decide : 0 < 8) hd
  have hc : (↑(8 : Nat) : ℝ) ≤ (↑(3 : Nat) : ℝ)*c 5 := by
    norm_num
    linarith [five_price]
  by_cases hs : Simple G
  · have low := patch_recursion hs (done hs) s hd (by decide) (by decide) hc
    omega
  have low := scaled_short hs s hd (by decide) (by decide) hc
  omega

theorem eight_price : 7/2 ≤ c 8 := by
  have lo := (scaled_test (by decide : 0 < 8) 7 2).mpr (fun _ hd => eight_lower hd)
  norm_num at lo
  linarith

end

end Multiplicidad.KWW
