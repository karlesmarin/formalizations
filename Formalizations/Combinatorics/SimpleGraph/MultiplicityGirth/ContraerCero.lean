/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadContraccion
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AristasUnitarias

/-!
# Contracción de una arista de longitud cero

Si todo soporte binario no nulo pesa al menos d>0, una arista de peso cero tiene extremos distintos. Al contraerla, el bit olvidado se rellena de forma única por la ecuación de paridad correspondiente. La biyección entre palabras conserva pesos, cardinal, cota de distancia y coste total.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La arista contraída puede estar en un multigrafo con lazos y paralelas en otras posiciones. No se presupone que los pesos cero estén separados ni se introduce un supuesto externo de aciclicidad.

## Main results

* `contractEquiv`: Biyectividad entre códigos antes y después de contraer
* `omit_weight`: Conservación del peso de cada palabra al quitar una arista de peso cero
* `contract_state`: Conservación del rango, la cota de distancia y el coste
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E} {e : E}
variable {w : E → Nat} {b d m : Nat}

def fill (G : Multi V E) (e : E) (y : Rest e → ZMod 2) (i : E) : ZMod 2 :=
  if h : i = e then deletedBit G e y else y ⟨i,h⟩

theorem omit_fill (G : Multi V E) (e : E) (y : Rest e → ZMod 2) :
    omitEdge e (fill G e y) = y := by
  funext a
  simp [omitEdge,fill,a.property]

theorem fill_omit (ne : G.src e ≠ G.dst e) {x : E → ZMod 2} (hx : Valid G x) :
    fill G e (omitEdge e x) = x := by
  funext a
  by_cases eq : a = e
  · subst a
    simp [fill,((valid_contract ne x).mp hx).2]
  simp [fill,eq,omitEdge]

theorem fill_valid (ne : G.src e ≠ G.dst e) {y : Rest e → ZMod 2}
    (hy : Valid (contracted G e) y) : Valid G (fill G e y) := by
  rw [valid_contract ne,omit_fill]
  exact ⟨hy,by simp [fill]⟩

def contractEquiv (ne : G.src e ≠ G.dst e) : Words G ≃ Words (contracted G e) where
  toFun := fun x => ⟨omitEdge e x.val,((valid_contract ne _).mp x.property).1⟩
  invFun := fun y => ⟨fill G e y.val,fill_valid ne y.property⟩
  left_inv := fun x => Subtype.ext (fill_omit ne x.property)
  right_inv := fun y => Subtype.ext (omit_fill G e y.val)

theorem omit_weight (zero : w e = 0) (x : E → ZMod 2) :
    weight (omitEdge e w) (omitEdge e x) = weight w x := by
  rw [weight_sum,weight_sum,Fintype.sum_eq_add_sum_subtype_ne
    (fun i => if x i ≠ 0 then w i else 0) e,zero,ite_self,zero_add]
  rfl

theorem omit_cost (zero : w e = 0) : cost (omitEdge e w) = cost w := by
  unfold cost
  rw [Fintype.sum_eq_add_sum_subtype_ne w e,zero,zero_add]
  rfl

theorem contract_state (hd : 0 < d) (state : Realizes G b d m w) (zero : w e = 0) :
    Realizes (contracted G e) b d m (omitEdge e w) := by
  have ne := no_light_loop state.2.1 (e := e) (by omega)
  refine ⟨(Nat.card_congr (contractEquiv ne)).symm.trans state.1,?_,
    (omit_cost zero).trans state.2.2⟩
  intro y valid nz
  have n : fill G e y ≠ 0 := by
    intro eq
    apply nz
    rw [← omit_fill G e y,eq]
    rfl
  have low := state.2.1 _ (fill_valid ne valid) n
  rwa [← omit_weight zero,omit_fill] at low

end

end Multiplicidad.Subdivision
