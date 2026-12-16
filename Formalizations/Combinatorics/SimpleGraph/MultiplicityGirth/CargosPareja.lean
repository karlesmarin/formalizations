/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CobroCircular
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.VecinosEnlaces
public import Mathlib.Data.Fintype.BigOperators

/-!
# Cobro total de los excesos en el ciclo de diferencias

Se colocan los dos extremos de cada enlace en las posiciones de un único ciclo de longitud 2r. Si 3≤g y r<g, la suma de los excesos por extremo cubre el cobro mínimo para r−2p posiciones, con p=1 en caminos y p=0 en ciclos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La condición adicional de paridad para el radio mínimo se trata por separado.

## Main results

* `Circle.charges`: Cota global por dos enlaces vecinos
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V} {p g : Nat}
variable {D : Duo G p} (C : Circle D) (T : Links D I)

include C in
theorem Circle.charges (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth) (lo : D.r < g) :
    (D.r-2*p)*toll g D.r ≤ 2*∑ i, T.slack g i := by
  have b := charges_at (r := D.r) (c := toll g D.r)
    (fun t : I × Bool => C.place T t.1 t.2) (fun t => T.slack g t.1)
    (fun t => C.place_lt T t.1 t.2) (C.place_inj T)
    (fun a b => C.neighboring T hg gir lo a.1 b.1 a.2 b.2)
  have f := C.num_links T
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool,
    show 2*D.r - Fintype.card I*2 = 2*p by omega] at b
  simp only [Fintype.sum_bool,Finset.sum_add_distrib] at b
  rw [Nat.sub_mul]
  omega

end

end Multiplicidad.Pareja
