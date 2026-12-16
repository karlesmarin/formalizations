/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MargenCruces18

/-!
# Distancia dos para los extremos de cada camino largo

Cada enlace de la semilla une dos posiciones R distintas y cada tapa
une dos posiciones L distintas. Los pasos de los brazos entre posiciones
internas alternan la paridad y todo paso transversal toca un punto nuevo.
En consecuencia los extremos de un camino largo no son vecinos antes de
añadir los caminos largos. El potencial con valores 0 y 2 en los extremos
y 1 en los demás puntos proporciona los cortes necesarios para u+2,
siempre que u ≥ 3 y u ≤ 4(6t+2).

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Refinamiento del corte de los once caminos largos para la construcción de dieciocho caminos.

## Main results

* `web_opposite`: Dos posiciones interiores vecinas no tienen la misma paridad.
* `long_far_two`: Los extremos largos admiten separación dos.
* `network_safe_two`: Red completa segura al nivel u+2.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Corte Multiplicidad.Semilla Multiplicidad.Orden Point

def parity (t : Nat) (x : Point) : Option Nat := (armSlot t x).map (fun q => q.2 % 2)

theorem parity_along {t j b : Nat} {a : ArmID} (hj : j ≤ span t)
    (h : parity t (along t a j) = some b) : b = j % 2 := by
  by_cases z : j = 0
  · subst j
    rw [along_first] at h
    cases e : a.2 <;> simp [e,parity,pole,armSlot,oldArm] at h
  by_cases top : j = span t
  · subst j
    rw [along_last] at h
    cases e : a.2 <;> simp [e,parity,farPole,armSlot,oldArm] at h
  have int : armSlot t (along t a j) = some (a,j) :=
    (arm_fresh t).inside a trivial j (by omega) (show j < span t by omega)
  simpa [parity,int] using h.symm

theorem web_opposite {t u b : Nat} {x y : Point} (h : web t u x y)
    (hx : parity t x = some b) (hy : parity t y = some b) : False := by
  rcases h with (q|⟨a,j,_,hj,pair⟩)|⟨r,j,_,hj,pair⟩
  · rcases q with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [parity,armSlot,oldArm] at hx
  · change j < span t at hj
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have l := parity_along (show j ≤ span t by omega) (a := a) hx
      have r := parity_along hj (a := a) hy
      omega
    · have r := parity_along hj (a := a) hx
      have l := parity_along (show j ≤ span t by omega) (a := a) hy
      omega
  · change j < linkLen u at hj
    have inside (k : Nat) (hk : 0 < k) (high : k < linkLen u) :
        parity t ((roads t (linkLen u) true).path r k) ≠ some b := by
      change parity t (through t (linkLen u) r k) ≠ some b
      rw [through_inside _ _ hk high]
      simp [parity,armSlot]
    by_cases start : j = 0
    · have bad := inside (j+1) (by omega) (by unfold linkLen; omega)
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact bad hy
      · exact bad hx
    · have bad := inside j (by omega) hj
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact bad hx
      · exact bad hy

theorem long_sites {t u : Nat} (r : Road) (hr : (roads t u false).ok r) :
    source t r ≠ sink t r ∧
      ∃ b, parity t (source t r) = some b ∧ parity t (sink t r) = some b := by
  cases r with
  | cross _ _ _ => exact False.elim (Bool.false_ne_true hr.1.symm)
  | cap k i =>
    refine ⟨?_,1,?_,?_⟩ <;> simp [source,sink,label,parity,armSlot]
  | base e =>
    have h : e ∈ links := hr.2
    simp [links] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨?_,0,?_,?_⟩ <;> simp [source,sink,parity,armSlot,oldArm]

theorem long_far_two {t u : Nat} (hu : 3 ≤ u) (r : Road)
    (hr : (roads t u false).ok r) :
    (roads t u false).Far (u+2) (web t u) r := by
  obtain ⟨ne,b,src,dst⟩ := long_sites r hr
  let f (z : Point) := if z = source t r then 0 else if z = sink t r then 2 else 1
  refine ⟨f,?_,?_,?_,?_⟩
  · intro z
    change f z ≤ u
    unfold f
    split_ifs <;> omega
  · intro x y he
    have neg : ¬ (x = source t r ∧ y = sink t r) := by
      rintro ⟨rfl,rfl⟩
      exact web_opposite he src dst
    have rev : ¬ (x = sink t r ∧ y = source t r) := by
      rintro ⟨rfl,rfl⟩
      exact web_opposite he dst src
    unfold UnitGap f
    split_ifs <;> first | omega | grind
  · change f (source t r) = 0
    simp [f]
  · change u+2 ≤ u + f (through t u r u)
    rw [through_end _ _ (by omega)]
    simp [f,ne.symm]

theorem network_safe_two {t u : Nat} (hu : 3 ≤ u) (lo : u ≤ 4*(6*t+2)) :
    Safe (u+2) (network t u) :=
  Paths.safe_add (web_safe_two lo) (long_fresh t (by omega)) (long_far_two hu)

end Multiplicidad.Montaje
