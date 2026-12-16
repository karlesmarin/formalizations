/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ColumnasTernarias

/-!
# Cobertura por seis combinaciones de filas

Una matriz de bits con al menos dieciséis filas distintas, rango
binario cinco y rango ternario a lo sumo cinco admite seis combinaciones
lineales binarias no nulas que utilizan cada columna como máximo dos
veces. Se admiten combinaciones repetidas. La prueba emplea la cobertura
finita y no afirma que las seis combinaciones pertenezcan al conjunto de
filas observado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma matricial del certificado de rango cinco. La interpretación gráfica se deja a los módulos de incidencia.

## Main results

* `row_transfer`: La lectura de una combinación coincide con el producto escalar certificado.
* `six_rows`: Cobertura doble por seis palabras no nulas del espacio de filas.
-/

@[expose] public section

namespace Multiplicidad.BasesCinco

open Matrix Multiplicidad.Mascaras
open scoped Classical
noncomputable section

variable {ι E : Type} [Fintype ι] (D : ι → E → Nat)

theorem row_transfer (b : Fin 5 → E) {v : ι → ZMod 2} {x a : Fin 32} {e : E}
    (hx : (sub D b 2).vecMul v = readTwo x)
    (ha : (sub D b 2).mulVec (readTwo a) = (over D 2).col e) :
    ((over D 2).vecMul v e).val = binary x a := by
  rw [binary_val,← hx]
  change (dotProduct v ((over D 2).col e)).val =
    (dotProduct ((sub D b 2).vecMul v) (readTwo a)).val
  rw [← ha,Matrix.dotProduct_mulVec]

variable [Fintype E]

theorem six_rows (bits : ∀ i e, D i e < 2)
    (rank : (over D 2).rank = 5) (other : (over D 3).rank ≤ 5)
    (many : 16 ≤ Fintype.card ι) (inj : Function.Injective (over D 2).row) :
    ∃ v : Fin 6 → ι → ZMod 2,
      (∀ j, (over D 2).vecMul (v j) ≠ 0) ∧
      ∀ e, (∑ j, ((over D 2).vecMul (v j) e).val) ≤ 2 := by
  obtain ⟨b,ind⟩ := get_basis (over D 2) rank
  have card : 16 ≤ (Finset.univ.image (project D b)).card := by
    rw [projected_size D b rank.le ind inj]
    exact many
  obtain ⟨w,nz,cov⟩ := cover_six card (projected_full D b ind)
  have ex (j : Fin 6) := realise_row (over D 2) (b := b) ind (readTwo (w j))
  choose v hv using ex
  refine ⟨v,?_,?_⟩
  · intro j h
    apply nz j
    apply packTwo.injective
    change readTwo (w j) = readTwo 0
    rw [zero_two,← hv j]
    funext l
    exact congrFun h (b l)
  · intro e
    obtain ⟨a,c,ha,same⟩ := column_forms D b bits rank.le other card ind e
    have cap := cov a c (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact same i)
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) cap
    exact (row_transfer D b (hv j) ha).le

end

end Multiplicidad.BasesCinco
