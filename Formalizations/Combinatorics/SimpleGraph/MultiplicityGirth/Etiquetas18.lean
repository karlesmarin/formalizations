/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Intercalar18

/-!
# Etiquetas del núcleo y de los vértices nuevos en cada pareja

Se identifica el lado A con el orden 0 a 1 y el lado B con el orden
3 a 2. Los dos últimos sitios derechos de cada brazo conservan su número
del núcleo, al igual que los polos. Tras retirar los extremos de las dos
rutas, cada sitio izquierdo y cada sitio derecho anterior a los dos últimos
se usa exactamente una vez. Los vértices del interior reciben etiquetas
frescas, distintas de las de los caminos comunes de enlace.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Prueba para los cuatro estados locales y todos los niveles t, con d = 2 + 6t. No supone disjunción de los interiores antes de contarlos.

## Main results

* `local_count`: Recuento de sitios tras quitar los dos extremos de cada recorrido.
* `fresh_sites`: Las etiquetas de los sitios interiores no se solapan con el núcleo.
* `no_old_end`: Los extremos conservan dos números distintos del núcleo.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares Multiplicidad.Traza
open Multiplicidad.Pares.Site

/-- Los cinco enlaces del núcleo, los seis de los inicios y los transversales. -/
inductive Road where
  | base (e : Edge)
  | cap (k : Fin 3) (side : Bool)
  | cross (k : Fin 3) (side : Bool) (level : Nat)
deriving DecidableEq

inductive Point where
  | old (i : Nat)
  | aux (k : Fin 3) (x : Site)
  | mid (r : Road) (j : Nat)
deriving DecidableEq

open Point

def pole (i : Bool) := if i then 3 else 0
def farPole (i : Bool) := if i then 2 else 1
def oldW (k : Fin 3) (i : Bool) := if i then 11 + 2*k.val else 4 + 2*k.val
def oldZ (k : Fin 3) (i : Bool) := if i then 10 + 2*k.val else 5 + 2*k.val

def label (k : Fin 3) (t : Nat) : Site → Point
  | first i => old (pole i)
  | left i j => aux k (left i j)
  | right i j => if j = 6*t then old (oldW k i)
    else if j = 6*t+1 then old (oldZ k i) else aux k (right i j)

def finish (a b : Bool) (t : Nat) (i : Bool) : Site :=
  if bit a b i then first i else right i (6*t+1)

def target (k : Fin 3) (i active : Bool) : Nat := if active then pole i else oldZ k i

def middle (a b : Bool) (t : Nat) (i : Bool) : List Site := inner (routes a b t i)

theorem no_old_end (k : Fin 3) (i active : Bool) : oldW k i ≠ target k i active := by
  cases i <;> cases active <;> simp [target, oldW, oldZ, pole]
  omega

theorem at_w (k : Fin 3) (t : Nat) (i : Bool) :
    label k t (right i (6*t)) = old (oldW k i) := by simp [label]

theorem at_end (k : Fin 3) (a b : Bool) (t : Nat) (i : Bool) :
    label k t (finish a b t i) = old (target k i (bit a b i)) := by
  cases h : bit a b i <;> simp [finish, h, label, target]

theorem split_route (a b : Bool) (t : Nat) (i : Bool) :
    routes a b t i = right i (6*t) :: (middle a b t i ++ [finish a b t i]) := by
  have P := matched a b t i
  apply peel_ends P.hd P.last
  split <;> simp

def activeSite (t : Nat) : Site → Nat
  | first _ => 0
  | left _ j => if j < 6*t+2 then 1 else 0
  | right _ j => if j < 6*t then 1 else 0

def localSites (a b : Bool) (t : Nat) : List Site := middle a b t false ++ middle a b t true

theorem local_count (a b : Bool) (t : Nat) (x : Site) :
    (localSites a b t).count x = activeSite t x := by
  have h := reordered a b t x
  rw [split_route a b t false, split_route a b t true] at h
  rw [localSites, List.count_append]
  cases x with
  | first i | left i _ | right i _ =>
    cases i <;> cases a <;> cases b <;>
      simp [finish, useCount, bit, activeSite, List.count_cons, beq_iff_eq] at h ⊢ <;>
      first | omega | (split_ifs at h ⊢ <;> omega)

theorem fresh_sites (k : Fin 3) (a b : Bool) (t : Nat) :
    (localSites a b t).map (label k t) = (localSites a b t).map (aux k) := by
  apply List.map_congr_left
  intro x hx
  have n := List.count_pos_iff.mpr hx
  rw [local_count] at n
  cases x with
  | first i => simp [activeSite] at n
  | left i j => rfl
  | right i j =>
    have lt : j < 6*t := by
      by_contra h
      simp [activeSite, h] at n
    simp [label, Nat.ne_of_lt lt, show j ≠ 6*t+1 by omega]

theorem available (a b : Bool) (t : Nat) (i : Bool) (x : Site) (hx : x ∈ routes a b t i) :
    desired a b t x = 1 := by
  have h : x ∈ inventory a b t := by
    cases i <;> simp [inventory, hx]
  have pos := List.count_pos_iff.mpr h
  have top := List.nodup_iff_count_le_one.mp (no_repeat a b t) x
  rw [cover] at pos top
  omega

end Multiplicidad.Montaje
