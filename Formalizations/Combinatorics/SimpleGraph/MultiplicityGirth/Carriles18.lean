/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Circulo18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Interior18

/-!
# Incorporación certificada de enlaces cortos y largos

A los seis brazos y dos conectores se añaden primero todos los enlaces
transversales de longitud ⌈g/2⌉+3 y después los once largos de longitud g.
Se verifican la propiedad de los interiores y su separación respecto a
todas las capas previas. En el régimen g≥3 y 4(6t+2)≥g, la proyección
circular y el criterio de cortes certifican esta relación. Falta comparar
los tramos así indexados con las listas concretas de los dieciocho órdenes.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Traslado de la clasificación de las aristas del artículo al certificado de 0079.

## Main results

* `short_fresh`: Los interiores de enlaces cortos son privados.
* `long_fresh`: Los interiores de enlaces largos evitan los brazos y los enlaces cortos.
* `network_safe`: Certificado de la unión de las tres capas bajo las cotas de longitud.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Corte Multiplicidad.Semilla Multiplicidad.Orden Point

def source (t : Nat) : Road → Point
  | .base e => old e.1
  | .cap k i => label k t (.left i 0)
  | .cross k i j => label k t (.right i j)

def sink (t : Nat) : Road → Point
  | .base e => old e.2
  | .cap k i => label k t (.left i 1)
  | .cross k i j => label k t (.left (!i) (j+2))

def transverse : Road → Bool
  | .cross .. => true
  | _ => false

def validRoad (t : Nat) : Road → Prop
  | .base e => e ∈ links
  | .cap .. => True
  | .cross _ _ j => j < 6*t

def through (t n : Nat) (r : Road) (j : Nat) :=
  if j = 0 then source t r else if j = n then sink t r else mid r (j-1)

def roadSlot (b : Bool) : Point → Option (Road × Nat)
  | mid r j => if transverse r = b then some (r, j+1) else none
  | _ => none

def roads (t n : Nat) (b : Bool) : Paths Road Point :=
  ⟨fun r => transverse r = b ∧ validRoad t r, n, through t n, roadSlot b⟩

def web (t g : Nat) := (roads t (linkLen g) true).add (armGraph t)
def network (t g : Nat) := (roads t g false).add (web t g)

theorem through_start (t n : Nat) (r : Road) : through t n r 0 = source t r := rfl
theorem through_end {n : Nat} (t : Nat) (r : Road) (hn : 0 < n) :
    through t n r n = sink t r := by simp [through, Nat.ne_of_gt hn]

theorem through_inside {n j : Nat} (t : Nat) (r : Road) (hj : 0 < j) (hn : j < n) :
    through t n r j = mid r (j-1) := by
  simp [through, Nat.ne_of_gt hj, Nat.ne_of_lt hn]

theorem no_slot_label (b : Bool) (k : Fin 3) (t : Nat) (x : Multiplicidad.Pares.Site) :
    roadSlot b (label k t x) = none := by
  cases x <;> simp only [label] <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem no_slot_ends (b : Bool) (t : Nat) (r : Road) :
    roadSlot b (source t r) = none ∧ roadSlot b (sink t r) = none := by
  cases r with
  | base _ => exact ⟨rfl,rfl⟩
  | cap _ _ | cross _ _ _ => simp [source,sink,no_slot_label]

theorem no_slot_along (b : Bool) (t : Nat) (a : ArmID) (j : Nat) :
    roadSlot b (along t a j) = none := by
  unfold along
  split
  · rfl
  split
  · rfl
  split <;> exact no_slot_label _ _ _ _

theorem no_slot_armGraph (b : Bool) {t : Nat} {x y : Point} (h : armGraph t x y) :
    roadSlot b x = none ∧ roadSlot b y = none := by
  rcases h with q|⟨a,j,_,_,pair⟩
  · rcases q with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨rfl,rfl⟩
  · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [arms,no_slot_along]

theorem no_slot_short {r : Road} (hr : transverse r = true) (t n j : Nat) :
    roadSlot false (through t n r j) = none := by
  unfold through
  split
  · exact (no_slot_ends ..).1
  split
  · exact (no_slot_ends ..).2
  simp [roadSlot,hr]

theorem roads_fresh {t n : Nat} {b : Bool} (hn : 0 < n) {E : Point → Point → Prop}
    (clear : ∀ {x y}, E x y → roadSlot b x = none ∧ roadSlot b y = none) :
    (roads t n b).Fresh E := by
  refine ⟨clear,?_,?_⟩
  · intro r _
    change roadSlot b (through t n r 0) = none ∧ roadSlot b (through t n r n) = none
    rw [through_start,through_end _ _ hn]
    exact no_slot_ends ..
  · intro r h j hj htop
    have hr : transverse r = b := h.1
    change roadSlot b (through t n r j) = some (r,j)
    change j < n at htop
    rw [through_inside _ _ hj htop]
    simp [roadSlot,hr, Nat.sub_add_cancel hj]

theorem short_fresh (t g : Nat) : (roads t (linkLen g) true).Fresh (armGraph t) :=
  roads_fresh (by unfold linkLen; omega) (no_slot_armGraph true)

theorem long_fresh (t : Nat) {g : Nat} (hg : 0 < g) :
    (roads t g false).Fresh (web t g) := by
  apply roads_fresh hg
  intro x y he
  rcases he with h|⟨r,j,hr,_,pair⟩
  · exact no_slot_armGraph false h
  · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [roads,no_slot_short hr.1]

theorem short_far {t g : Nat} (lo : g ≤ 4*(6*t+2)) (r : Road)
    (hr : (roads t (linkLen g) true).ok r) :
    (roads t (linkLen g) true).Far g (armGraph t) r := by
  cases r with
  | base _ | cap _ _ => exact False.elim (Bool.false_ne_true hr.1)
  | cross k i j =>
    have single : g ≤ linkLen g + (span t - 3) := by
      unfold linkLen halfUp span
      omega
    obtain ⟨f,bound,lip,zero,far⟩ :=
      (project_cross k i (show j < 6*t from hr.2) (two_links g) single).2
    refine ⟨f,bound,lip,zero,?_⟩
    change g ≤ linkLen g + f (through t (linkLen g) (.cross k i j) (linkLen g))
    rw [through_end _ _ (by unfold linkLen; omega)]
    exact far

theorem network_safe {t g : Nat} (hg : 3 ≤ g) (lo : g ≤ 4*(6*t+2)) :
    Safe g (network t g) := by
  have two : g ≤ 2 * span t := by unfold span; omega
  have short : Safe g (web t g) :=
    Paths.safe_add (arms_safe two) (short_fresh t g) (short_far lo)
  refine Paths.safe_add short (long_fresh t (by omega)) ?_
  intro r _
  refine ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩, rfl, ?_⟩
  exact Nat.le_refl g

end Multiplicidad.Montaje
