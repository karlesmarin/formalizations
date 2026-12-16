/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Disjuntos18

/-!
# Descomposición de cada selección en seis sustituciones y aristas fijas

Se leen los tres brazos del primer triple desde el polo 0 y los del segundo
desde el polo 3. En cada pareja se sustituye una arista por brazo. Las cinco
conexiones antiguas y las aristas que no cambian se reconocen por separado.
La partición para las dieciocho selecciones y la tabla que identifica cada
arista a sustituir se verifican por reducción en el núcleo de Lean.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Esta parte usa solo la semilla finita de dieciséis vértices. No evalúa los enlaces para longitudes acotadas.

## Main results

* `partition`: Descomposición exacta del conjunto elegido como permutación de listas.
* `decode_key`: El decodificador reconoce la pareja y el lado, para ambos bits.
* `other_edges`: Las demás aristas son conectores o extremos reservados.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares

def bitA (c : Choice) (k : Fin 3) := pick c.1 c.2.1 k
def bitB (c : Choice) (k : Fin 3) := pick c.1 c.2.2 k

def act (c : Choice) (k : Fin 3) (i : Bool) := bit (bitA c k) (bitB c k) i

def key (k : Fin 3) (i onArm : Bool) : Edge :=
  edge (oldW k i) (target k i onArm)

def keyed (c : Choice) (k : Fin 3) (i : Bool) := key k i (act c k i)

def toReplace (c : Choice) : List Edge :=
  [keyed c 0 false, keyed c 0 true, keyed c 1 false, keyed c 1 true,
   keyed c 2 false, keyed c 2 true]

def tailEdge (k : Fin 3) (i : Bool) : Edge := edge (oldZ k i) (farPole i)

def keep (c : Choice) (k : Fin 3) (i : Bool) : List Edge :=
  if act c k i then [tailEdge k i] else []

def stays (c : Choice) : List Edge :=
  connectors c.1 ++ keep c 0 false ++ keep c 0 true ++ keep c 1 false ++
    keep c 1 true ++ keep c 2 false ++ keep c 2 true

def plain : List Edge :=
  [(0,2),(1,3),tailEdge 0 false,tailEdge 0 true,tailEdge 1 false,tailEdge 1 true,
    tailEdge 2 false,tailEdge 2 true]

/-- Hay dos posibles aristas por cada sitio de sustitución. -/
def lookup : Edge → Option (Fin 3 × Bool)
  | (0,4) | (4,5) => some (0,false)
  | (0,6) | (6,7) => some (1,false)
  | (0,8) | (8,9) => some (2,false)
  | (3,11) | (10,11) => some (0,true)
  | (3,13) | (12,13) => some (1,true)
  | (3,15) | (14,15) => some (2,true)
  | _ => none

set_option maxHeartbeats 1500000 in
theorem partition (c : Choice) : (selected c).Perm (links ++ stays c ++ toReplace c) := by
  have check : ∀ b : Bool, ∀ i j : Fin 3,
      (selected (b,i,j)).Perm (links ++ stays (b,i,j) ++ toReplace (b,i,j)) := by decide +kernel
  exact check c.1 c.2.1 c.2.2

theorem decode_key (k : Fin 3) (i z : Bool) :
    lookup (key k i z) = some (k,i) ∧ key k i z ∉ links := by
  have check : ∀ k : Fin 3, ∀ i z : Bool,
      lookup (key k i z) = some (k,i) ∧ key k i z ∉ links := by decide +kernel
  exact check k i z

theorem plain_decode (e : Edge) (h : e ∈ plain) : lookup e = none ∧ e ∉ links := by
  have check : ∀ e ∈ plain, lookup e = none ∧ e ∉ links := by decide +kernel
  exact check e h

theorem other_edges (c : Choice) (e : Edge) (h : e ∈ stays c) : e ∈ plain := by
  have check : ∀ b : Bool, ∀ i j : Fin 3, ∀ e ∈ stays (b,i,j), e ∈ plain := by
    decide +kernel
  exact check c.1 c.2.1 c.2.2 e h

theorem replace_index (c : Choice) (e : Edge) (h : e ∈ toReplace c) :
    ∃ (k : Fin 3) (i : Bool), e = keyed c k i := by
  simp only [toReplace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,false,rfl⟩
  · exact ⟨0,true,rfl⟩
  · exact ⟨1,false,rfl⟩
  · exact ⟨1,true,rfl⟩
  · exact ⟨2,false,rfl⟩
  · exact ⟨2,true,rfl⟩

end Multiplicidad.Montaje
