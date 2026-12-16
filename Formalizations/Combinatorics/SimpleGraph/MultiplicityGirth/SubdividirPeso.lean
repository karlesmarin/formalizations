/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadSubdivision

/-!
# Partición de una longitud entera positiva sin cambiar el código

Una arista de longitud k≥2 se sustituye por dos de longitudes k−1 y 1 con un vértice nuevo. El coste total se conserva, y cada palabra tiene el mismo peso al copiar el bit. Con pesos positivos disminuye estrictamente la diferencia entre coste total y número de aristas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La operación conserva la cota de distancia también en presencia de lazos y multiaristas. El decremento final presupone que ya se eliminaron las aristas de peso cero.

## Main results

* `split_cost`: Invariancia del coste total
* `split_weight`: Conservación del peso de cada palabra
* `split_state`: Conservación de rango, distancia y masa
* `split_drop`: Disminución estricta de la longitud pendiente de subdividir
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type}

def splitWeight (e : E) (w : E → Nat) : Option E → Nat
  | none => 1
  | some a => if a = e then w e - 1 else w a

variable {e : E} {w : E → Nat}

theorem split_positive (big : 2 ≤ w e) (pos : ∀ a, 0 < w a) :
    ∀ a, 0 < splitWeight e w a := by
  intro a
  cases a with
  | none => exact Nat.zero_lt_one
  | some a =>
    simp only [splitWeight]
    split
    · omega
    exact pos a

variable [Fintype E] {G : Multi V E} {b d m : Nat}

theorem split_cost (big : 2 ≤ w e) : cost (splitWeight e w) = cost w := by
  unfold cost
  rw [Fintype.sum_option,Fintype.sum_eq_add_sum_subtype_ne _ e,
    Fintype.sum_eq_add_sum_subtype_ne w e]
  have rest (i : Rest e) : splitWeight e w (some i.val) = w i.val := by
    simp [splitWeight,i.property]
  simp_rw [rest]
  simp only [splitWeight,↓reduceIte]
  omega

theorem split_weight (big : 2 ≤ w e) (x : E → ZMod 2) :
    weight (splitWeight e w) (copy e x) = weight w x := by
  rw [weight_sum,weight_sum,Fintype.sum_option,Fintype.sum_eq_add_sum_subtype_ne _ e,
    Fintype.sum_eq_add_sum_subtype_ne (fun i => if x i ≠ 0 then w i else 0) e]
  have rest (i : Rest e) : splitWeight e w (some i.val) = w i.val := by
    simp [splitWeight,i.property]
  simp_rw [rest]
  simp only [splitWeight,copy,↓reduceIte]
  rw [← add_assoc]
  apply congrArg (· + (∑ i : Rest e, if x i.val ≠ 0 then w i.val else 0))
  by_cases z : x e = 0 <;> simp [z]
  omega

theorem split_state (state : Realizes G b d m w) (big : 2 ≤ w e) :
    Realizes (splitEdge G e) b d m (splitWeight e w) := by
  refine ⟨(split_count G e).trans state.1,?_,
    (split_cost big).trans state.2.2⟩
  intro z good ne
  have eq := copy_forget (equal_bits good)
  have nz : forget z ≠ 0 := by
    intro hz
    rw [hz] at eq
    exact ne (eq.symm.trans (by funext a; cases a <;> rfl))
  have low := state.2.1 _ (forget_valid good) nz
  rwa [← split_weight big,eq] at low

theorem split_drop (state : Realizes G b d m w) (pos : ∀ a, 0 < w a) (big : 2 ≤ w e) :
    m - Nat.card (Option E) < m - Nat.card E := by
  have low : (∑ _a : Option E, (1 : Nat)) ≤ cost (splitWeight e w) :=
    Finset.sum_le_sum (fun a _ => split_positive big pos a)
  rw [split_cost big,state.2.2,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at low
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]
  rw [Fintype.card_option] at low
  omega

end

end Multiplicidad.Subdivision
