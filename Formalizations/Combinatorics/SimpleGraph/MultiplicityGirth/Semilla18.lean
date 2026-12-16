/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Init

/-!
# Dieciocho caminos de Hamilton con los mismos extremos en el núcleo

Los seis caminos comunes se contraen a sus extremos y se abre el de 4 a 7.
Un bit fija los dos conectores y en cada terna se distingue un brazo. Para cada
una de las 18 elecciones se da un orden explícito de los 16 vértices. Lean comprueba
la permutación, los extremos y todas las aristas sin orientación. Se recupera la
elección del conjunto de aristas, aun olvidando su orden y multiplicidad. El
alargamiento, las subdivisiones de las conexiones y la cintura se tratan aparte.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Los recorridos candidatos proceden de ver_dieciocho.py. El núcleo de Lean los contrasta con la definición de los brazos y de las conexiones.

## Main results

* `hamilton`: Cobertura exacta, extremos y aristas de cada recorrido.
* `distinguish`: Inyectividad de la familia por sus aristas no orientadas.
* `eighteen`: Dieciocho recorridos distintos incluso después de abrir la conexión común.
-/

@[expose] public section

namespace Multiplicidad.Semilla

/-- El primer bit activa o desactiva los dos conectores a la vez. -/
abbrev Choice := Bool × Fin 3 × Fin 3

abbrev Edge := Nat × Nat

def edge (u v : Nat) : Edge := (min u v, max u v)

theorem edge_symm (u v : Nat) : edge u v = edge v u := by
  simp only [edge, Nat.min_comm u v, Nat.max_comm u v]

def pick (b : Bool) (i j : Fin 3) : Bool := (i == j) == b

/-- Se usa la lectura del núcleo, de 0 a 1 y de 2 a 3. -/
def arm (p w : Nat) (active : Bool) : List Edge :=
  if active then [edge p w, edge (w+1) (p+1)] else [edge w (w+1)]

def triple (p w : Nat) (b : Bool) (i : Fin 3) : List Edge :=
  arm p w (pick b i 0) ++ arm p (w+2) (pick b i 1) ++ arm p (w+4) (pick b i 2)

def links : List Edge := [(5,8), (6,11), (9,12), (10,15), (13,14)]

def connectors (b : Bool) : List Edge := if b then [(0,2), (1,3)] else []

def selected (c : Choice) : List Edge :=
  links ++ connectors c.1 ++ triple 0 4 c.1 c.2.1 ++ triple 2 10 c.1 c.2.2

def edges (xs : List Nat) : List Edge := xs.zipWith edge xs.tail

def route : Choice → List Nat
  | (false, 0, 0) => [4, 5, 8, 0, 6, 11, 10, 15, 3, 13, 14, 2, 12, 9, 1, 7]
  | (false, 0, 1) => [4, 5, 8, 0, 6, 11, 3, 15, 10, 2, 14, 13, 12, 9, 1, 7]
  | (false, 0, 2) => [4, 5, 8, 0, 6, 11, 3, 13, 14, 15, 10, 2, 12, 9, 1, 7]
  | (false, 1, 0) => [4, 0, 8, 5, 1, 9, 12, 2, 14, 13, 3, 15, 10, 11, 6, 7]
  | (false, 1, 1) => [4, 0, 8, 5, 1, 9, 12, 13, 14, 2, 10, 15, 3, 11, 6, 7]
  | (false, 1, 2) => [4, 0, 8, 5, 1, 9, 12, 2, 10, 15, 14, 13, 3, 11, 6, 7]
  | (false, 2, 0) => [4, 0, 6, 11, 10, 15, 3, 13, 14, 2, 12, 9, 8, 5, 1, 7]
  | (false, 2, 1) => [4, 0, 6, 11, 3, 15, 10, 2, 14, 13, 12, 9, 8, 5, 1, 7]
  | (false, 2, 2) => [4, 0, 6, 11, 3, 13, 14, 15, 10, 2, 12, 9, 8, 5, 1, 7]
  | (true, 0, 0) => [4, 0, 2, 10, 15, 14, 13, 12, 9, 8, 5, 1, 3, 11, 6, 7]
  | (true, 0, 1) => [4, 0, 2, 12, 9, 8, 5, 1, 3, 13, 14, 15, 10, 11, 6, 7]
  | (true, 0, 2) => [4, 0, 2, 14, 13, 12, 9, 8, 5, 1, 3, 15, 10, 11, 6, 7]
  | (true, 1, 0) => [4, 5, 8, 9, 12, 13, 14, 15, 10, 2, 0, 6, 11, 3, 1, 7]
  | (true, 1, 1) => [4, 5, 8, 9, 12, 2, 0, 6, 11, 10, 15, 14, 13, 3, 1, 7]
  | (true, 1, 2) => [4, 5, 8, 9, 12, 13, 14, 2, 0, 6, 11, 10, 15, 3, 1, 7]
  | (true, 2, 0) => [4, 5, 8, 0, 2, 10, 15, 14, 13, 12, 9, 1, 3, 11, 6, 7]
  | (true, 2, 1) => [4, 5, 8, 0, 2, 12, 9, 1, 3, 13, 14, 15, 10, 11, 6, 7]
  | (true, 2, 2) => [4, 5, 8, 0, 2, 14, 13, 12, 9, 1, 3, 15, 10, 11, 6, 7]

set_option maxHeartbeats 2000000 in
theorem hamilton (c : Choice) :
    (route c).Perm (List.range 16) ∧ (route c).head? = some 4 ∧
    (route c).getLast? = some 7 ∧ (edges (route c)).Perm (selected c) := by
  have check : ∀ b : Bool, ∀ i j : Fin 3,
      (route (b,i,j)).Perm (List.range 16) ∧ (route (b,i,j)).head? = some 4 ∧
      (route (b,i,j)).getLast? = some 7 ∧
      (edges (route (b,i,j))).Perm (selected (b,i,j)) := by decide +kernel
  exact check c.1 c.2.1 c.2.2

def indexOfArm (b x y : Bool) : Fin 3 :=
  if x == b then 0 else if y == b then 1 else 2

def decode (has : Edge → Bool) : Choice :=
  let b := has (0,2)
  (b, indexOfArm b (has (0,4)) (has (0,6)), indexOfArm b (has (2,10)) (has (2,12)))

set_option maxHeartbeats 1000000 in
theorem recover (c : Choice) : decode (selected c).contains = c := by
  have check : ∀ b : Bool, ∀ i j : Fin 3,
      decode (selected (b,i,j)).contains = (b,i,j) := by decide +kernel
  exact check c.1 c.2.1 c.2.2

theorem distinguish (c c' : Choice)
    (h : ∀ e, e ∈ selected c ↔ e ∈ selected c') : c = c' := by
  have eq : (selected c).contains = (selected c').contains := by
    funext e
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, h e])
  exact (recover c).symm.trans ((congrArg decode eq).trans (recover c'))

theorem eighteen : Function.Injective (fun c : Choice => fun e => e ∈ edges (route c)) := by
  intro c c' h
  apply distinguish
  intro e
  rw [← (hamilton c).2.2.2.mem_iff, ← (hamilton c').2.2.2.mem_iff]
  exact Iff.of_eq (congrFun h e)

end Multiplicidad.Semilla
