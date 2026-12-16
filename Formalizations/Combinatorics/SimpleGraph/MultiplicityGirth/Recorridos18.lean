/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Periodos18
public import Mathlib.Data.List.Chain

/-!
# Recorridos de las parejas de brazos para cualquier longitud admisible

Cada brazo tiene d = n + 2 bloques L,R. Se omiten las conexiones antiguas y,
si el bit del brazo vale uno, la arista final desde z hasta el último polo.
Se comprime cada conexión común a una arista. Se construyen dos órdenes
de vértices por inducción en n. Cada paso añade exactamente las dos aristas
indicadas a cada salida w. Se justifican la adyacencia y los extremos de los
dos órdenes, incluso cuando el extremo corresponde al brazo opuesto.
La cobertura sin repetición de los interiores se demuestra por recuento en
el módulo de cobertura. Ninguna afirmación de cintura se supone aquí.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Construcción local para thm:eighteen. Lectura de la primera terna de 0 a 1 y de la segunda de 3 a 2.

## Main results

* `walk`: Cada recorrido utiliza solo las conexiones y la selección alternante fijadas.
* `matched`: A los 6t pasos hay un recorrido por pareja original de extremos.
-/

@[expose] public section

namespace Multiplicidad.Pares

open Port

inductive Site where
  | first (i : Bool)
  | left (i : Bool) (j : Nat)
  | right (i : Bool) (j : Nat)
deriving DecidableEq

open Site

/-- El límite superior de los índices lo pone el soporte finito de los recorridos. -/
def Adj (a b : Bool) : Site → Site → Prop
  | first i, left k j | left k j, first i => i = k ∧ j = 0 ∧ bit a b i = true
  | left i j, left k m => i = k ∧ (j = 0 ∧ m = 1 ∨ j = 1 ∧ m = 0)
  | right k m, left i j | left i j, right k m =>
      (i = k ∧ j = if bit a b i then m+1 else m) ∨ (i = !k ∧ j = m+2)
  | _, _ => False

theorem flip_adj {a b : Bool} {x y : Site} (h : Adj a b x y) : Adj a b y x := by
  cases x <;> cases y <;> simp only [Adj] at * <;> grind

def terminal (a b : Bool) (n : Nat) : Port → Site
  | w i => right i n
  | other i => if bit a b i then first i else right i (n+1)

def extra (a b : Bool) (n : Nat) : Port → List Site
  | w i => [left (!i) (n+2), right (!i) (if bit a b (!i) then n+1 else n+2)]
  | other _ => []

def start (a b i : Bool) : List Site :=
  if bit a b i then [right i 0, left i 1, left i 0, first i]
  else [right i 0, left i 0, left i 1, right i 1]

def walkList (a b : Bool) : Nat → Bool → List Site
  | 0, i => start a b i
  | n+1, i =>
    (extra a b n (advance a b n (w i))).reverse ++ walkList a b n i ++
      extra a b n (advance a b n (other i))

structure Connect (a b : Bool) (x y : Site) (l : List Site) : Prop where
  hd : l.head? = some x
  last : l.getLast? = some y
  path : l.IsChain (Adj a b)

variable {a b : Bool} {x y z u : Site} {l r : List Site}

theorem Connect.symm (p : Connect a b x y l) : Connect a b y x l.reverse := by
  refine ⟨by simp [p.last], by simp [p.hd], List.isChain_reverse.mpr ?_⟩
  exact p.path.imp (fun _ _ h => flip_adj h)

theorem Connect.join (p : Connect a b x y l) (q : Connect a b z u r) (bridge : Adj a b y z) :
    Connect a b x u (l ++ r) := by
  refine ⟨by simp [List.head?_append, p.hd], by simp [List.getLast?_append, q.last],
    p.path.append q.path ?_⟩
  simp [p.last, q.hd, bridge]

theorem extend {n : Nat} {e : Port} (p : Connect a b x (terminal a b n e) l) :
    Connect a b x (terminal a b (n+1) (step a b e)) (l ++ extra a b n e) := by
  cases e with
  | other i =>
    cases h : bit a b i <;> simp [extra, step, terminal, h] at p ⊢ <;> exact p
  | w i =>
    have link : Adj a b (terminal a b n (w i)) (left (!i) (n+2)) := by simp [Adj, terminal]
    apply p.join _ link
    cases h : bit a b (!i) <;> constructor <;> simp [extra, step, terminal, h, Adj]

theorem walk (a b : Bool) (n : Nat) (i : Bool) :
    Connect a b (terminal a b n (advance a b n (w i)))
      (terminal a b n (advance a b n (other i))) (walkList a b n i) := by
  induction n with
  | zero =>
    cases h : bit a b i <;> constructor <;>
      simp [start, walkList, advance, terminal, h, Adj]
  | succ n ih =>
    have h := (extend (extend ih).symm).symm
    simpa only [advance, walkList, List.reverse_append, List.reverse_reverse,
      List.append_assoc] using h

/-- Elegimos la trayectoria que llega al brazo i después de 6t pasos. -/
def routes (a b : Bool) (t : Nat) (i : Bool) : List Site :=
  walkList a b (6*t) (armIndex a b t i)

theorem matched (a b : Bool) (t : Nat) (i : Bool) :
    Connect a b (right i (6*t))
      (if bit a b i then first i else right i (6*t+1)) (routes a b t i) := by
  have h := walk a b (6*t) (armIndex a b t i)
  rw [(restore a b t _).1, (restore a b t _).2, involutive] at h
  exact h

end Multiplicidad.Pares
