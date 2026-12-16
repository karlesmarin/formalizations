/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CincoColumnas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness

/-!
# Cierre por suma en el caso de dieciséis filas de rango bajo

Si una matriz binaria de rango a lo sumo cuatro tiene al menos
dieciséis filas distintas, entonces estas filas agotan el espacio
que generan y por tanto están cerradas por suma. No se requiere
que el espacio generado sea todo el de ciclos de un grafo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Tratamiento separado del caso en que las diferencias no generan cinco dimensiones.

## Main results

* `closed_rows`: Las sumas de dos filas vuelven a ser filas de la matriz.
-/

@[expose] public section

namespace Multiplicidad.BasesCinco

open Matrix Module
open scoped Classical
noncomputable section

variable {ι E : Type} [Fintype ι] [Fintype E]

theorem closed_rows (M : Matrix ι E (ZMod 2))
    (small : M.rank ≤ 4) (many : 16 ≤ Fintype.card ι)
    (inj : Function.Injective M.row) :
    ∀ i j, ∃ k, M.row k = M.row i + M.row j := by
  let W := Submodule.span (ZMod 2) (Set.range M.row)
  let f (i : ι) : W := ⟨M.row i,Submodule.subset_span ⟨i,rfl⟩⟩
  let _ : Fintype W := Fintype.ofFinite W
  have bound : Fintype.card W ≤ 16 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W),ZMod.card]
    change 2 ^ finrank (ZMod 2) (Submodule.span _ (Set.range M.row)) ≤ 2^4
    rw [← Matrix.rank_eq_finrank_span_row]
    exact Nat.pow_le_pow_right (by decide) small
  have single : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  have size := Fintype.card_le_of_injective f single
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨single,by omega⟩
  intro i j
  obtain ⟨k,hk⟩ := bij.2 (f i + f j)
  exact ⟨k,congrArg Subtype.val hk⟩

end

end Multiplicidad.BasesCinco
