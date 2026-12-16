/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ComprobarRamas

/-!
# Comprobador de coberturas enteras mediante recorridos cerrados

Cada arista se identifica por el par no ordenado de sus índices entre 0 y 15. Un recorrido codificado se cierra con su primera etiqueta. Se comprueba que cada arista está presente y que no se repite en el recorrido. La lista completa se distribuye en q capas de bits por arista. Una coincidencia se traslada a la siguiente capa, hasta agotar q. El test incorpora la razón solicitada y excluye q nulo y las palabras vacías. La interpretación métrica se demuestra por separado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Rutina del piloto de coberturas cúbicas. El ejemplo de prueba usa un cuadrado de cuatro aristas. No supone correcta la optimización numérica del productor.

## Main results

* `square_pack`: Control positivo de un recorrido en el cuadrado.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

def edgeNo (x y : Nat) : Nat := 16*min (x%16) (y%16) + max (x%16) (y%16)

def circuitFrom (first now : Nat) : List Nat → List Nat
  | [] => [edgeNo now first]
  | y :: ys => edgeNo now y :: circuitFrom first y ys

def labelsFrom : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, z => (z &&& 15) :: labelsFrom k (z >>> 4)

def circuit (z : Nat) : List Nat :=
  match labelsFrom (z &&& 31) (z >>> 5) with
  | [] => []
  | x :: xs => circuitFrom x x xs

def marks : List Nat → Nat
  | [] => 0
  | e :: es => (1 <<< e) ||| marks es

def walkOK (a : Nat) : List Nat → Bool
  | [] => true
  | e :: es => a.testBit e && !(marks es).testBit e && walkOK a es

def circuitOK (a z : Nat) : Bool :=
  let w := circuit z
  !w.isEmpty && walkOK a w

def room : Nat → List Nat → Bool
  | x, [] => x == 0
  | x, b :: bs => room (x &&& b) bs

def occupy : Nat → List Nat → List Nat
  | _, [] => []
  | x, b :: bs => (x ||| b) :: occupy (x &&& b) bs

def allocate : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, bs => room x bs && allocate xs (occupy x bs)

def rings : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z &&& 0x1fffffffffffffffff) :: rings n (z >>> 69)

def packOK (r s a q : Nat) (ws : List Nat) : Bool :=
  q > 0 && r*q ≤ s*ws.length && ws.all (circuitOK a) &&
    allocate (ws.map (fun x => marks (circuit x))) (List.replicate q 0)

def leaf (r s z : Nat) : Bool :=
  let t := script z
  packOK r s (matrix z) (t &&& 7) (rings ((t >>> 3) &&& 31) (t >>> 8))

theorem square_pack : leaf 1 1 0xc84081240000000000000000000000000000000000000000000000000005000a0005000a = true := by
  decide +kernel

end Multiplicidad.TablaCubica
