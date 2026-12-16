/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadEstrellas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteRestante
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PromediosSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TechoCodigo

/-!
# Cota sistólica en grafos cúbicos simples de rango tres o seis

Se deducen las cotas 2d en rango tres y 3d en rango seis por las dos sumas del lema 2.4 de Kennard, Wiemeler y Wilking. Cada estrella deja rango al menos uno en rango tres. En rango seis, borrar las cinco aristas incidentes en uno u otro extremo de una arista deja rango al menos tres.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Las longitudes son enteros no negativos y d≥3. Para el segundo caso se usa la cota c₃≥2 del rango menor. La reducción a grafos cúbicos simples queda separada de estos recuentos.

## Main results

* `star_residual`: El complemento de cada estrella en rango tres cuesta al menos d
* `cubic_three`: Cota de 2d en el caso cúbico simple de rango tres
* `patch_residual`: El complemento de cada vecindad de arista en rango seis cuesta al menos 2d
* `cubic_six`: Cota de 3d en el caso cúbico simple de rango seis a partir del rango tres
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Sistole
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {w : E → Nat} {d m : Nat}

theorem star_residual (hs : Simple G) (hc : Cubic G) (state : Realizes G 3 d m w)
    (hd : 3 ≤ d) (v : V) (hv : v ∈ active G) : (∑ e ∈ star G v, w e) + d ≤ m := by
  obtain ⟨i,hi⟩ := active_iff.mp hv
  have room : ((star G v).erase i).card + 1 ≤ 3 := by
    rw [Finset.card_erase_of_mem hi,hc _ hv]
  have low := mass_left state hd (star_forced hs hi) room (by decide)
    (by simp [one_c] : (↑(1 : Nat) : ℝ) ≤ c 1)
  simpa only [one_mul] using low

theorem cubic_three (hs : Simple G) (hc : Cubic G) (state : Realizes G 3 d m w)
    (hd : 3 ≤ d) : 2*d ≤ m :=
  star_average hs hc state (star_residual hs hc state hd)

theorem patch_residual (h : 2 ≤ c 3) (hs : Simple G) (hc : Cubic G)
    (state : Realizes G 6 d m w) (hd : 3 ≤ d) (i : E) :
    (∑ e ∈ patch G i, w e) + 2*d ≤ m := by
  obtain ⟨K,size,cut⟩ := patch_forced hs hc i
  exact mass_left state hd cut (by omega : K.card + 3 ≤ 6) (by decide) (by simpa using h)

theorem cubic_six (h : 2 ≤ c 3) (hs : Simple G) (hc : Cubic G)
    (state : Realizes G 6 d m w) (hd : 3 ≤ d) : 3*d ≤ m :=
  patch_average hs hc state (patch_residual h hs hc state hd)

end

end Multiplicidad.KWW
