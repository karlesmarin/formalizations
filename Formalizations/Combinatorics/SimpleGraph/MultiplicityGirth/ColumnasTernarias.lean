/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ProyeccionCinco

/-!
# Las mismas cinco columnas bastan en característica tres

Una matriz de bits de rango a lo sumo cinco en cada cuerpo conserva
la independencia de cinco columnas al pasar de dos a tres elementos
si sobre ellas se observan al menos dieciséis filas distintas. En tal
caso cualquier otra columna tiene una expresión lineal binaria y otra
ternaria que coinciden como valores naturales en las filas elegidas.
Aquí se usa la prueba finita de exclusión de hiperplanos ternarios.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Traslado de los certificados de máscaras a las columnas de la matriz de diferencias.

## Main results

* `independent_three`: Las columnas independientes binarias siguen siéndolo módulo tres.
* `column_forms`: Expresiones compatibles de cada columna en ambos cuerpos.
-/

@[expose] public section

namespace Multiplicidad.BasesCinco

open Matrix Multiplicidad.Mascaras
open scoped Classical
noncomputable section

variable {ι E : Type} [Fintype ι] (D : ι → E → Nat) (b : Fin 5 → E)

omit [Fintype ι] in
theorem read_ternary (bits : ∀ i e, D i e < 2) (i : ι) (c : Fin 243) :
    ternary (project D b i) c = ((sub D b 3).mulVec (readThree c) i).val := by
  rw [ternary_val]
  simp_rw [digits_project D b bits]
  rfl

theorem independent_three (bits : ∀ i e, D i e < 2)
    (card : 16 ≤ (Finset.univ.image (project D b)).card)
    (ind : Function.Injective (sub D b 2).mulVec) :
    Function.Injective (sub D b 3).mulVec := by
  change Function.Injective (sub D b 3).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  obtain ⟨c,hc⟩ := packThree.surjective v
  change readThree c = v at hc
  subst v
  have eq : c = 0 := by
    refine ternary_independent card (projected_full D b ind) ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [read_ternary D b bits, hv]
    rfl
  exact eq ▸ zero_three

variable [Fintype E]

theorem column_forms (bits : ∀ i e, D i e < 2)
    (rank : (over D 2).rank ≤ 5) (other : (over D 3).rank ≤ 5)
    (card : 16 ≤ (Finset.univ.image (project D b)).card)
    (ind : Function.Injective (sub D b 2).mulVec) (e : E) :
    ∃ (a : Fin 32) (c : Fin 243),
      (sub D b 2).mulVec (readTwo a) = (over D 2).col e ∧
      ∀ i, binary (project D b i) a = ternary (project D b i) c := by
  have third := independent_three D b bits card ind
  obtain ⟨v,hv⟩ := represented (over D 2) rank (b := b) ind e
  obtain ⟨u,hu⟩ := represented (over D 3) other (b := b) third e
  obtain ⟨a,ha⟩ := packTwo.surjective v
  obtain ⟨c,hc⟩ := packThree.surjective u
  change readTwo a = v at ha
  change readThree c = u at hc
  subst v u
  refine ⟨a,c,hv,fun i => ?_⟩
  rw [binary_val,read_project D b,read_ternary D b bits]
  change (((over D 2).submatrix id b).mulVec (readTwo a) i).val =
    (((over D 3).submatrix id b).mulVec (readThree c) i).val
  rw [hv,hu]
  change (D i e : ZMod 2).val = (D i e : ZMod 3).val
  rw [ZMod.val_natCast_of_lt (bits _ _),ZMod.val_natCast_of_lt ((bits _ _).trans (by decide))]

end

end Multiplicidad.BasesCinco
