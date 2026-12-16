/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Etiquetas18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Orden18
public import Mathlib.Data.List.Count

/-!
# Cobertura de los dos recorridos con los caminos comunes subdivididos

Se insertan g−1 vértices en cada conexión larga y ⌈g/2⌉+2 en cada
conexión transversal, respetando la orientación de la marcha. Se cuentan
las visitas conjuntas de las dos rutas tras retirar sus extremos del núcleo.
La fórmula es independiente de los dos bits e incluye todos los niveles t.
Quedan por juntar las tres parejas y los enlaces entre parejas. El recuento
no establece por sí solo la cintura del grafo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Prueba para los interiores de cada pareja y para cualquier estado local de los dos bits mediante una suma de contribuciones por enlace.

## Main results

* `lift_ends`: Extremos de la trayectoria tras las inserciones.
* `interiors`: Recuento de visitas de las dos rutas una vez quitados sus extremos.
* `free_of_old`: Las rutas no introducen otra visita a un vértice del núcleo.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares Multiplicidad.Traza
open Multiplicidad.Pares.Site Point

def slots (g : Nat) : Road → Nat
  | .base _ | .cap _ _ => g-1
  | .cross _ _ _ => Orden.halfUp g + 2

def cable (g : Nat) (r : Road) := (List.range (slots g r)).map (mid r)

def gap (k : Fin 3) (g : Nat) : Site → Site → List Point
  | left i p, left _ _ => if p = 0 then cable g (.cap k i) else (cable g (.cap k i)).reverse
  | right h j, left i _ => if i = h then [] else cable g (.cross k h j)
  | left i _, right h j => if i = h then [] else (cable g (.cross k h j)).reverse
  | _, _ => []

def lifted (k : Fin 3) (t g : Nat) (a b i : Bool) :=
  weave (label k t) (gap k g) (routes a b t i)

def inside (k : Fin 3) (t g : Nat) (a b i : Bool) := inner (lifted k t g a b i)

theorem lift_ends (k : Fin 3) (t g : Nat) (a b i : Bool) :
    lifted k t g a b i =
    old (oldW k i) :: (inside k t g a b i ++ [old (target k i (bit a b i))]) := by
  have P := matched a b t i
  have last : (routes a b t i).getLast? = some (finish a b t i) := P.last
  apply peel_ends
  · rw [lifted, (extreme _ _ _).1, P.hd, Option.map_some, at_w]
  · rw [lifted, (extreme _ _ _).2, last, Option.map_some, at_end]
  · exact fun h => no_old_end _ _ _ (Point.old.inj h)

def onCap (k : Fin 3) (g : Nat) (v : Point) (i : Bool) :=
  (cable g (.cap k i)).count v

def onCross (k : Fin 3) (g : Nat) (v : Point) (i : Bool) (j : Nat) :=
  (cable g (.cross k i j)).count v

theorem piece_cost (k : Fin 3) (g : Nat) (v : Point) :
    (fun x y => (gap k g x y).count v) = fee (onCap k g v) (onCross k g v) := by
  funext x y
  cases x <;> cases y <;> simp only [gap, fee, onCap, onCross, List.count_nil] <;>
    split <;> simp

theorem inside_count (k : Fin 3) (t g : Nat) (a b i : Bool) (v : Point) :
    (inside k t g a b i).count v = ((middle a b t i).map (label k t)).count v +
    toll (fee (onCap k g v) (onCross k g v)) (routes a b t i) := by
  have ins : (lifted k t g a b i).count v = ((routes a b t i).map (label k t)).count v +
      toll (fee (onCap k g v) (onCross k g v)) (routes a b t i) := by
    rw [lifted, insert_count, piece_cost]
  have orig : (routes a b t i).map (label k t) = old (oldW k i) ::
      ((middle a b t i).map (label k t) ++ [old (target k i (bit a b i))]) := by
    rw [split_route]
    simp only [List.map_cons, List.map_append, List.map_nil, at_w, at_end]
  rw [lift_ends, orig] at ins
  simp only [List.count_cons, List.count_append] at ins
  omega

def ownSite (k : Fin 3) (t : Nat) : Point → Nat
  | aux k' x => if k' = k then activeSite t x else 0
  | _ => 0

theorem site_count (k : Fin 3) (t : Nat) (a b : Bool) (v : Point) :
    ((localSites a b t).map (label k t)).count v = ownSite k t v := by
  rw [fresh_sites]
  cases v with
  | old i | mid _ _ =>
    rw [List.count_eq_zero_of_not_mem (by simp)]
    rfl
  | aux h x =>
    by_cases eq : h = k
    · subst h
      rw [List.count_map_of_injective _ (aux k) (fun _ _ h => (Point.aux.inj h).2), local_count]
      simp [ownSite]
    · rw [List.count_eq_zero_of_not_mem (by simp [Ne.symm eq])]
      simp [ownSite, eq]

def visits (k : Fin 3) (t g : Nat) (v : Point) :=
  ownSite k t v + onCap k g v false + onCap k g v true + through (onCross k g v) (6*t)

theorem interiors (k : Fin 3) (t g : Nat) (a b : Bool) (v : Point) :
    (inside k t g a b false).count v + (inside k t g a b true).count v = visits k t g v := by
  have h := site_count k t a b v
  rw [localSites, List.map_append, List.count_append] at h
  have fee_sum := route_tolls (onCap k g v) (onCross k g v) a b t
  rw [inside_count, inside_count, visits]
  omega

theorem free_of_old (k : Fin 3) (t g : Nat) (a b i : Bool) (j : Nat) :
    old j ∉ inside k t g a b i := by
  have no (r : Road) : (cable g r).count (old j) = 0 :=
    List.count_eq_zero_of_not_mem (by simp [cable])
  have h := interiors k t g a b (old j)
  have none : through (onCross k g (old j)) (6*t) = 0 := by
    unfold through
    induction List.range (6*t) with
    | nil => rfl
    | cons x xs ih => simp [onCross, no]
  rw [visits, none, onCap, onCap, no, no] at h
  simp only [ownSite] at h
  intro hin
  have pos := List.count_pos_iff.mpr hin
  cases i <;> omega

end Multiplicidad.Montaje
