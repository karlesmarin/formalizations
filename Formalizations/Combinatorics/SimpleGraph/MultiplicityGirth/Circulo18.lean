/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Brazos18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Orden18

/-!
# Distancia de los extremos de cada enlace corto en la proyección circular

Se asigna a todo paso de los conectores y de los seis brazos una
coordenada en el círculo de perímetro 2s. Los conectores se colapsan y cada
paso de un brazo proyecta a distancia a lo sumo uno. Los extremos de
cada enlace corto R_j y L_{j+2} de brazos emparejados distan s−3.
La distancia al primer extremo, truncada a la longitud del enlace,
separa los extremos tanto como requiere el criterio de corte.
La conclusión se refiere al subgrafo previo a insertar los enlaces.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Proyección explícita que tiene en cuenta la lectura de la segunda terna de 3 a 2.

## Main results

* `coord_along`: Posición de cada paso del brazo en el semicírculo asignado.
* `project_step`: No expansión de los pasos de brazos y conectores.
* `project_cross`: Distancia s−3 en el círculo y potencial acotado para los enlaces cortos.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Corte Multiplicidad.Orden Point

def coord (t : Nat) (x : Point) : Nat :=
  match armSlot t x with
  | some (a,p) => point (span t) a.2 p
  | none => if x = old 0 then 0 else if x = old 2 then 2*span t else span t

theorem coord_along (t : Nat) (a : ArmID) (j : Nat) (hj : j ≤ span t) :
    coord t (along t a j) = point (span t) a.2 j := by
  by_cases z : j = 0
  · subst j
    rw [along_first]
    cases e : a.2 <;> simp [pole, coord, armSlot, oldArm, point]
  by_cases top : j = span t
  · subst j
    rw [along_last]
    cases e : a.2 <;> simp [farPole, coord, armSlot, oldArm, point]
    omega
  have int : armSlot t (along t a j) = some (a,j) :=
    (arm_fresh t).inside a trivial j (by omega) (show j < span t by omega)
  simp [coord, int]

theorem point_bound {s p : Nat} (i : Bool) (hp : p ≤ s) : point s i p ≤ 2*s := by
  cases i <;> simp [point] <;> omega

theorem project_step (t : Nat) {x y : Point} (h : armGraph t x y) :
    coord t x ≤ 2*span t ∧ coord t y ≤ 2*span t ∧
    circular (span t) (coord t x) (coord t y) ≤ 1 := by
  rcases h with q | ⟨a,j,_,hj,pair⟩
  · rcases q with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [coord,armSlot,oldArm,circular,linear] <;> omega
  · change j < span t at hj
    have first := coord_along t a j (by omega)
    have last := coord_along t a (j+1) hj
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [arms, first, last] <;>
      cases e : a.2 <;> simp only [point, Bool.false_eq_true, ↓reduceIte, circular, linear] <;>
      omega

def projection (t n : Nat) (u x : Point) :=
  min n (circular (span t) (coord t u) (coord t x))

theorem projection_lip {t : Nat} (n : Nat) {u x y : Point} (hu : coord t u ≤ 2*span t)
    (h : armGraph t x y) : UnitGap (projection t n u x) (projection t n u y) := by
  obtain ⟨hx,hy,d⟩ := project_step t h
  have a := triangle hu hx hy
  have b := triangle hu hy hx
  have rev : circular (span t) (coord t y) (coord t x) ≤ 1 := by
    unfold circular linear at *
    omega
  unfold UnitGap projection
  omega

theorem project_cross {t j : Nat} (k : Fin 3) (i : Bool) (hj : j < 6*t)
    {g n : Nat} (twice : g ≤ 2*n) (single : g ≤ n + (span t - 3)) :
    let x := label k t (.right i j)
    let y := label k t (.left (!i) (j+2))
    circular (span t) (coord t x) (coord t y) = span t - 3 ∧
    (∃ f : Point → Nat, (∀ z, f z ≤ n) ∧ (∀ {u v}, armGraph t u v → UnitGap (f u) (f v)) ∧
      f x = 0 ∧ g ≤ n + f y) := by
  intro x y
  have cx : coord t x = point (span t) i (2*j+2) := by
    have h := coord_along t (k,i) (2*j+2) (by unfold span; omega)
    rw [along_right] at h
    exact h
  have cy : coord t y = point (span t) (!i) (2*j+5) := by
    have h := coord_along t (k,!i) (2*(j+2)+1) (by unfold span; omega)
    rw [along_left t (k,!i) (show j+2 < 6*t+2 by omega),
      show 2*(j+2)+1 = 2*j+5 by omega] at h
    exact h
  have far : circular (span t) (coord t x) (coord t y) = span t - 3 := by
    rw [cx, cy, opposite (by unfold span; omega)]
  have bx : coord t x ≤ 2*span t := cx.symm ▸ point_bound i (by unfold span; omega)
  refine ⟨far, projection t n x, fun z => Nat.min_le_left _ _, ?_, ?_, ?_⟩
  · exact fun h => projection_lip n bx h
  · simp [projection, circular, linear]
  · unfold projection
    rw [far]
    omega

end Multiplicidad.Montaje
