/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Carriles18

/-!
# Una unidad adicional por cambiar de triple

La proyección circular de los brazos colapsa los dos conectores.
Antes de truncar el potencial se suma una unidad cuando se ha cambiado
de triple. Los lados del brazo conservan el indicador y los conectores
conservan la distancia circular. Por tanto cada paso sigue costando a lo
sumo uno. Si u ≤ 4(6t+2), el corte de un enlace transversal con longitud
⌈u/2⌉+3 admite la cota u+2, incluso en el extremo u=4(6t+2).
El resultado de este módulo se limita al grafo sin los caminos largos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Refinamiento del corte transversal para la construcción de dieciocho caminos. Parámetro de construcción u, objetivo u+2.

## Main results

* `toll_lip`: Validez del potencial corregido en los brazos y los conectores.
* `short_far_two`: Distancia requerida entre los extremos de cada transversal.
* `web_safe_two`: Cortes para la red sin los caminos largos.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Corte Multiplicidad.Orden Point

def lane (t : Nat) (x : Point) : Bool :=
  match armSlot t x with
  | some (a,_) => a.2
  | none => if x = old 0 ∨ x = old 1 then false else true

theorem lane_along (t : Nat) (a : ArmID) (j : Nat) (hj : j ≤ span t) :
    lane t (along t a j) = a.2 := by
  by_cases z : j = 0
  · subst j
    rw [along_first]
    cases e : a.2 <;> simp [pole,lane,armSlot,oldArm]
  by_cases top : j = span t
  · subst j
    rw [along_last]
    cases e : a.2 <;> simp [farPole,lane,armSlot,oldArm]
  have int : armSlot t (along t a j) = some (a,j) :=
    (arm_fresh t).inside a trivial j (by omega) (show j < span t by omega)
  simp [lane,int]

def toll (t n : Nat) (u x : Point) :=
  min n (projection t n u x + if lane t x = lane t u then 0 else 1)

theorem toll_lip {t : Nat} (n : Nat) {u x y : Point} (hu : coord t u ≤ 2*span t)
    (h : armGraph t x y) : UnitGap (toll t n u x) (toll t n u y) := by
  have base := projection_lip n hu h
  have cases' : projection t n u x = projection t n u y ∨ lane t x = lane t y := by
    rcases h with q | ⟨a,j,_,hj,pair⟩
    · left
      rcases q with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
        simp [projection,coord,armSlot,oldArm,circular,linear] at hu ⊢ <;> omega
    · right
      change j < span t at hj
      have l := lane_along t a j (by omega)
      have r := lane_along t a (j+1) hj
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [arms,l,r]
  unfold UnitGap at base ⊢
  unfold toll
  rcases cases' with eq|eq
  · split_ifs <;> omega
  · rw [eq]
    omega

theorem short_far_two {t u : Nat} (lo : u ≤ 4*(6*t+2)) (r : Road)
    (hr : (roads t (linkLen u) true).ok r) :
    (roads t (linkLen u) true).Far (u+2) (armGraph t) r := by
  cases r with
  | base _ | cap _ _ => exact False.elim (Bool.false_ne_true hr.1)
  | cross k i j =>
    have hj : j < 6*t := hr.2
    let x := label k t (.right i j)
    let y := label k t (.left (!i) (j+2))
    have cx : coord t x = point (span t) i (2*j+2) := by
      have h := coord_along t (k,i) (2*j+2) (by unfold span; omega)
      rw [along_right] at h
      exact h
    have bx : coord t x ≤ 2*span t := cx.symm ▸ point_bound i (by unfold span; omega)
    have single : u ≤ linkLen u + (span t - 3) := by
      unfold linkLen halfUp span
      omega
    have dist : circular (span t) (coord t x) (coord t y) = span t - 3 :=
      (project_cross k i hj (two_links u) single).1
    have cross : lane t y ≠ lane t x := by
      simp [x,y,lane,armSlot,label,show j ≠ 6*t by omega,show j ≠ 6*t+1 by omega]
    refine ⟨toll t (linkLen u) x,fun _ => Nat.min_le_left _ _,fun h => toll_lip _ bx h,?_,?_⟩
    · change toll t (linkLen u) x x = 0
      simp [toll,projection,circular,linear]
    · change u+2 ≤ linkLen u + toll t (linkLen u) x (through t (linkLen u) (.cross k i j) (linkLen u))
      rw [through_end _ _ (by unfold linkLen; omega)]
      change u+2 ≤ linkLen u + toll t (linkLen u) x y
      unfold toll projection
      rw [ite_eq_right cross,dist]
      unfold linkLen halfUp span
      omega

theorem web_safe_two {t u : Nat} (lo : u ≤ 4*(6*t+2)) :
    Safe (u+2) (web t u) := by
  have two : u+2 ≤ 2 * span t := by unfold span; omega
  exact Paths.safe_add (arms_safe two) (short_fresh t u) (short_far_two lo)

end Multiplicidad.Montaje
