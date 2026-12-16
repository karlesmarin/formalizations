/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.EquivFin

/-!
# Cinco columnas independientes y lectura íntegra de las filas

Toda matriz finita de rango cinco sobre un cuerpo tiene cinco columnas
cuya aplicación lineal es inyectiva. Si el rango es a lo sumo cinco,
cualquier selección independiente de cinco columnas genera todas las
columnas y retiene la inyectividad de la familia de filas. La prueba
también produce todas las palabras de cinco coordenadas como combinación
lineal de filas restringidas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de álgebra lineal sobre un cuerpo arbitrario para la cobertura de rango cinco.

## Main results

* `get_basis`: Existencia de cinco columnas independientes.
* `represented`: Toda columna se expresa mediante la selección.
* `retain_rows`: Inyectividad de las filas tras restringir las coordenadas.
* `realise_row`: Las restricciones de las filas generan el espacio de cinco coordenadas.
-/

@[expose] public section

namespace Multiplicidad.BasesCinco

open Matrix Submodule Module

variable {ι E K : Type} [Fintype ι] [Fintype E] [Field K]
variable (M : Matrix ι E K) {b : Fin 5 → E}

omit [Fintype ι] in
theorem get_basis (rank : M.rank = 5) :
    ∃ b : Fin 5 → E, Function.Injective (M.submatrix id b).mulVec := by
  obtain ⟨κ,f,inj,eq,li⟩ := exists_linearIndependent' K M.col
  let _ : Finite κ := Finite.of_injective f inj
  let _ : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = 5 := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp li,Set.finrank,eq,
      ← Matrix.rank_eq_finrank_span_cols,rank]
  let e := (Fintype.equivFinOfCardEq card).symm
  exact ⟨f ∘ e,Matrix.mulVec_injective_iff.mpr (li.comp e e.injective)⟩

theorem represented (rank : M.rank ≤ 5)
    (ind : Function.Injective (M.submatrix id b).mulVec) (e : E) :
    ∃ a : Fin 5 → K, (M.submatrix id b).mulVec a = M.col e := by
  let P := M.submatrix id b
  have li : LinearIndependent K P.col := Matrix.mulVec_injective_iff.mp ind
  have sub : Set.range P.col ⊆ Set.range M.col := by
    rintro _ ⟨j,rfl⟩
    exact ⟨b j,rfl⟩
  have eq : span K (Set.range P.col) = span K (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono sub)
    rw [← Matrix.rank_eq_finrank_span_cols]
    have w := linearIndependent_iff_card_eq_finrank_span.mp li
    rw [Set.finrank,Fintype.card_fin] at w
    exact rank.trans_eq w
  have mem : M.col e ∈ span K (Set.range M.col) := subset_span ⟨e,rfl⟩
  rw [← eq,← Matrix.range_mulVecLin] at mem
  exact mem

theorem retain_rows (rank : M.rank ≤ 5)
    (ind : Function.Injective (M.submatrix id b).mulVec)
    (inj : Function.Injective M.row) :
    Function.Injective (M.submatrix id b).row := by
  intro i j h
  apply inj
  funext e
  obtain ⟨a,ha⟩ := represented M rank ind e
  change M.col e i = M.col e j
  rw [← ha]
  exact congrArg (fun v => dotProduct v a) h

omit [Fintype E] in
theorem realise_row (ind : Function.Injective (M.submatrix id b).mulVec)
    (x : Fin 5 → K) : ∃ c : ι → K, (M.submatrix id b).vecMul c = x :=
  (Matrix.mulVec_injective_iff.mp ind).vecMul_surjective x

end Multiplicidad.BasesCinco
