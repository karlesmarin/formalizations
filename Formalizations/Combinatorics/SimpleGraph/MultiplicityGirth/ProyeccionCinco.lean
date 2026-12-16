/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CifrasCinco
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CincoColumnas
public import Mathlib.Algebra.Field.ZMod

/-!
# Proyección íntegra de una matriz de bits al cubo de cinco coordenadas

La selección de cinco columnas independientes sobre el cuerpo binario
produce un conjunto de vectores que genera todo el cubo. Para una matriz
de rango cinco con filas distintas la proyección tiene exactamente tantas
palabras como filas. Se comprueba además la recuperación de cada cifra
cuando las entradas naturales de la matriz son cero o uno.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Puente entre la extracción de columnas y las condiciones de la verificación por máscaras.

## Main results

* `digits_project`: Lectura exacta de cada bit seleccionado.
* `projected_full`: Las palabras proyectadas no pertenecen a un hiperplano propio.
* `projected_size`: Se conserva el tamaño de la familia de filas.
-/

@[expose] public section

namespace Multiplicidad.BasesCinco

open Matrix Multiplicidad.Mascaras
open scoped Classical
noncomputable section

variable {ι E : Type} (D : ι → E → Nat) (b : Fin 5 → E)

def over (k : Nat) : Matrix ι E (ZMod k) :=
  Matrix.of (fun i e => (D i e : ZMod k))

def sub (k : Nat) : Matrix ι (Fin 5) (ZMod k) :=
  (over D k).submatrix id b

def project (i : ι) : Fin 32 :=
  packTwo.symm ((sub D b 2).row i)

theorem read_project (i : ι) : readTwo (project D b i) = (sub D b 2).row i :=
  packTwo.apply_symm_apply _

theorem digits_project (bits : ∀ i e, D i e < 2) (i : ι) (j : Fin 5) :
    digit 2 (project D b i).val j.val = D i (b j) := by
  have eq := congrArg (fun z : ZMod 2 => z.val) (congrFun (read_project D b i) j)
  change ((digit 2 (project D b i).val j.val : Nat) : ZMod 2).val =
    (D i (b j) : ZMod 2).val at eq
  rwa [ZMod.val_natCast_of_lt (by exact Nat.mod_lt _ (by decide)),
    ZMod.val_natCast_of_lt (bits _ _)] at eq

variable [Fintype ι]

theorem projected_full (ind : Function.Injective (sub D b 2).mulVec) :
    Full (Finset.univ.image (project D b)) := by
  intro a ha
  by_contra neg
  have h : (sub D b 2).mulVec (readTwo a) = 0 := by
    funext i
    have low : binary (project D b i) a < 2 := Nat.mod_lt _ (by decide)
    have off : binary (project D b i) a ≠ 1 :=
      fun hi => neg ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩
    have z : binary (project D b i) a = 0 := by omega
    rw [binary_val,read_project D b] at z
    exact (ZMod.val_eq_zero _).mp z
  have eq := ind (h.trans (Matrix.mulVec_zero _).symm)
  exact ha (packTwo.injective (eq.trans zero_two.symm))

theorem projected_size [Fintype E] (rank : (over D 2).rank ≤ 5)
    (ind : Function.Injective (sub D b 2).mulVec)
    (inj : Function.Injective (over D 2).row) :
    (Finset.univ.image (project D b)).card = Fintype.card ι := by
  rw [Finset.card_image_of_injective,Finset.card_univ]
  intro i j h
  refine retain_rows (K := ZMod 2) (over D 2) rank (b := b) ind inj ?_
  change (sub D b 2).row i = (sub D b 2).row j
  rw [← read_project,← read_project,h]

end

end Multiplicidad.BasesCinco
