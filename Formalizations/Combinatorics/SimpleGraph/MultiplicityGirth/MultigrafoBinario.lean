/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleosFinitos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Incidencia
public import Mathlib.Data.Fintype.BigOperators

/-!
# Código de incidencia y distancia ponderada de un multigrafo

Cada arista dispone de identificador propio y de dos extremos, que pueden coincidir. Las palabras binarias se comprueban contra toda función binaria en los vértices, es decir, contra todas las combinaciones de las filas de incidencia. Se registran el cardinal del código, la menor cota exigida del peso no nulo y la masa total.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Los identificadores permiten lazos y multiaristas en los pasos intermedios de contracción y subdivisión. La finitud del conjunto de aristas basta para las identidades de sumas.

## Main results

* `test_add`: Linealidad de la evaluación en las funciones de vértices
* `test_scale`: Escalado de la evaluación binaria
* `test_support`: Cada evaluación depende del soporte de la palabra
* `support_nonempty`: Una palabra es no nula exactamente cuando el soporte es no vacío
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Nucleos
open scoped Classical
noncomputable section

structure Multi (V E : Type) where
  src : E → V
  dst : E → V

variable {V E : Type}

def edge (G : Multi V E) (e : E) : Sym2 V := s(G.src e,G.dst e)

def Simple (G : Multi V E) : Prop :=
  (∀ e, G.src e ≠ G.dst e) ∧ Function.Injective (edge G)

def col (G : Multi V E) (f : V → ZMod 2) (e : E) : ZMod 2 := f (G.src e) + f (G.dst e)

variable [Fintype E]

def test (G : Multi V E) (x : E → ZMod 2) (f : V → ZMod 2) : ZMod 2 :=
  ∑ e, x e * col G f e

def Valid (G : Multi V E) (x : E → ZMod 2) : Prop := ∀ f, test G x f = 0

abbrev Words (G : Multi V E) := {x : E → ZMod 2 // Valid G x}

def support (x : E → ZMod 2) := Finset.univ.filter (fun e => x e ≠ 0)

def weight (w : E → Nat) (x : E → ZMod 2) : Nat := ∑ e ∈ support x, w e

def Distance (G : Multi V E) (d : Nat) (w : E → Nat) : Prop :=
  ∀ x, Valid G x → x ≠ 0 → d ≤ weight w x

def Realizes (G : Multi V E) (b d m : Nat) (w : E → Nat) : Prop :=
  Nat.card (Words G) = 2^b ∧ Distance G d w ∧ cost w = m

variable (G : Multi V E) (x : E → ZMod 2) (f g : V → ZMod 2)

theorem zero_valid : Valid G 0 := by
  intro u
  simp [test]

theorem test_add : test G x (f+g) = test G x f + test G x g := by
  unfold test
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [col,Pi.add_apply,← mul_add]
  rw [add_add_add_comm]

theorem test_scale (k : ZMod 2) :
    test G x (fun v => k*f v) = k * test G x f := by
  unfold test
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [col,← mul_add,mul_left_comm (x e) k]

theorem test_support : test G x f = ∑ e ∈ support x, col G f e := by
  unfold support test
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases z : x e = 0
  · simp [z]
  have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ z
  simp [one]

theorem weight_sum (w : E → Nat) :
    weight w x = ∑ e, if x e ≠ 0 then w e else 0 :=
  Finset.sum_filter _ _

theorem support_nonempty : (support x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro ⟨e,he⟩ eq
    exact (Finset.mem_filter.mp he).2 (congrFun eq e)
  intro ne
  by_contra miss
  apply ne
  funext e
  exact by_contra (fun hn => miss ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩)

end

end Multiplicidad.Subdivision
