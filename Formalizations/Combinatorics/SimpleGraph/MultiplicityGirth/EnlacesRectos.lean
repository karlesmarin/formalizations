/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PosicionesEnlaces

/-!
# Enlaces rectos y posiciones ocupadas

Un enlace es recto si sus extremos son antípodas sobre el ciclo. El conjunto de posiciones cubiertas por enlaces rectos se conserva por la involución antipodal y ocupa exactamente dos posiciones por enlace. Se conserva la orientación de los extremos en el predicado de incidencia.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Este cómputo usa la inyectividad de la colocación de extremos de enlaces positivos.

## Main results

* `Circle.straight_iff`: Definición de rectitud independiente de la orientación
* `Circle.slots_size`: Dos posiciones por enlace recto
* `Circle.slot_anti`: Cierre por antípodas
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V} {p g : Nat}
variable {D : Duo G p} (C : Circle D) (T : Links D I)

def Circle.Straight (i : I) := antipode D.r (C.place T i false) = C.place T i true

theorem Circle.straight_iff (i : I) (b : Bool) :
    C.Straight T i ↔ antipode D.r (C.place T i b) = C.place T i (!b) := by
  cases b
  · rfl
  · unfold Circle.Straight
    constructor
    · intro h
      rw [← h,anti_invol (C.place_lt T i false)]
      rfl
    · intro h
      change antipode D.r (C.place T i true) = C.place T i false at h
      rw [← h,anti_invol (C.place_lt T i true)]

def Circle.lines := Finset.univ.filter (C.Straight T)

def Circle.slots := ((C.lines T) ×ˢ (Finset.univ : Finset Bool)).image
  (fun t => C.place T t.1 t.2)

theorem Circle.line_iff {i : I} : i ∈ C.lines T ↔ C.Straight T i := by
  simp [Circle.lines]

theorem Circle.slot_iff {x : Nat} : x ∈ C.slots T ↔
    ∃ (i : I) (b : Bool), C.Straight T i ∧ C.place T i b = x := by
  simp [Circle.slots,Finset.mem_image,Prod.exists,C.line_iff T]

theorem Circle.slots_size : (C.slots T).card = 2*(C.lines T).card := by
  rw [Circle.slots,Finset.card_image_of_injective _ (C.place_inj T),Finset.card_product,
    Finset.card_univ,Fintype.card_bool,Nat.mul_comm]

theorem Circle.slots_in : C.slots T ⊆ Finset.range (2*D.r) := by
  intro x hx
  obtain ⟨i,b,_,rfl⟩ := (C.slot_iff T).mp hx
  exact Finset.mem_range.mpr (C.place_lt T i b)

theorem Circle.slot_at (i : I) (b : Bool) :
    C.place T i b ∈ C.slots T ↔ C.Straight T i := by
  rw [C.slot_iff T]
  constructor
  · rintro ⟨j,c,h,e⟩
    have d : (j,c) = (i,b) := C.place_inj T e
    have a : j=i := congrArg Prod.fst d
    exact a ▸ h
  · exact fun h => ⟨i,b,h,rfl⟩

theorem Circle.slot_anti {x : Nat} (hx : x ∈ C.slots T) : antipode D.r x ∈ C.slots T := by
  obtain ⟨i,b,h,rfl⟩ := (C.slot_iff T).mp hx
  rw [(C.straight_iff T i b).mp h,C.slot_at T]
  exact h

end

end Multiplicidad.Pareja
