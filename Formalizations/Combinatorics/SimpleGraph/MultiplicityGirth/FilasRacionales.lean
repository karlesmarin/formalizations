/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PerturbacionNucleo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LimpiarPesos
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Racionalidad de un punto determinado por filas de suma cero o uno

Las ecuaciones de sumas parciales iguales a cero o uno dan una matriz de coeficientes racionales. Si el sistema homogéneo real sólo admite el vector cero, también lo hace el racional. Una inversa por la izquierda sobre los racionales aplicada al segundo miembro de ceros y unos recupera todas las coordenadas del punto.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba permite matrices rectangulares con filas redundantes y no requiere que el óptimo sea único en todo el poliedro.

## Main results

* `row_kernel`: Paso del núcleo real trivial al núcleo racional trivial
* `row_inverse`: Existencia de una inversa racional por la izquierda
* `determined_rational`: Racionalidad de todas las coordenadas determinadas por las ecuaciones
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open Matrix
open scoped Classical
noncomputable section

variable {E : Type} [Fintype E] {x : E → ℝ}

def constraintRows (x : E → ℝ) : Matrix (unitSets x) E ℚ :=
  fun C e => if e ∈ C.val then 1 else 0

theorem row_eval (x z : E → ℝ) (C : unitSets x) :
    ((constraintRows x).map (Rat.castHom ℝ) *ᵥ z) C = ∑ e ∈ C.val, z e := by
  simp [mulVec, dotProduct, constraintRows, apply_ite, ite_mul]

theorem row_kernel (unique : ∀ h, Direction x h → h = 0) :
    LinearMap.ker (constraintRows x).toLin' = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  let q := Rat.castHom ℝ
  have dir : Direction x (q ∘ v) := by
    intro C hc
    change (∑ e ∈ (⟨C,hc⟩ : unitSets x).val, (q ∘ v) e) = 0
    rw [← row_eval,← RingHom.map_mulVec]
    change q (((constraintRows x).toLin' v) ⟨C,hc⟩) = 0
    rw [hv,Pi.zero_apply,map_zero]
  have zero := unique _ dir
  funext e
  have eq : (v e : ℝ) = 0 := congrFun zero e
  exact_mod_cast eq

theorem row_inverse (unique : ∀ h, Direction x h → h = 0) :
    ∃ B : Matrix E (unitSets x) ℚ, B * constraintRows x = 1 := by
  obtain ⟨g,li⟩ := LinearMap.exists_leftInverse_of_injective _ (row_kernel unique)
  refine ⟨LinearMap.toMatrix' g,?_⟩
  have h := congrArg LinearMap.toMatrix' li
  rwa [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at h

theorem rational_rhs (x : E → ℝ) : ∃ y : unitSets x → ℚ,
    (Rat.castHom ℝ) ∘ y = (constraintRows x).map (Rat.castHom ℝ) *ᵥ x := by
  refine ⟨fun C => if (∑ e ∈ C.val, x e) = 0 then 0 else 1,?_⟩
  funext C
  rw [row_eval]
  rcases C.property with eq|eq <;> simp [eq]

theorem determined_rational (unique : ∀ h, Direction x h → h = 0) : RationalPoint x := by
  obtain ⟨B,hB⟩ := row_inverse unique
  obtain ⟨y,hy⟩ := rational_rhs x
  let q := Rat.castHom ℝ
  have inv : B.map q * (constraintRows x).map q = 1 := by
    rw [← Matrix.map_mul,hB,Matrix.map_one _ (map_zero q) (map_one q)]
  intro e
  refine ⟨(B *ᵥ y) e,?_⟩
  change q ((B *ᵥ y) e) = x e
  rw [RingHom.map_mulVec,hy,mulVec_mulVec,inv,one_mulVec]

end

end Multiplicidad.Nucleos
