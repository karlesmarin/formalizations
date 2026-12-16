/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Init

/-!
# Transposición verificada de una matriz binaria de orden dieciséis

La posición 16i+j representa una incidencia dirigida. Cuatro permutaciones de bits intercambian los índices de fila y columna en las 256 posiciones. El núcleo reduce las condiciones sobre los índices. La identidad para cada matriz natural es simbólica y no requiere que sea simétrica. Las posiciones fuera del cuadro no intervienen.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Rutina del comprobador de cobertura de grafos cúbicos. No demuestra por sí sola el valor de una constante sistólica.

## Main results

* `wire_bit`: Acción sobre una posición de un intercambio válido.
* `transpose_bit`: Acción sobre las 256 posiciones de la matriz.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

def exchange (x d m : Nat) : Nat :=
  let z := (x ^^^ (x >>> d)) &&& m
  x ^^^ z ^^^ (z <<< d)

def high (d m i : Nat) : Bool := decide (d ≤ i) && m.testBit (i-d)

def clearWire (d m i : Nat) : Bool := !(m.testBit i && high d m i)

def wire (d m i : Nat) : Nat :=
  if m.testBit i then i+d else if high d m i then i-d else i

theorem wire_bit (x d m i : Nat) (ok : clearWire d m i) :
    (exchange x d m).testBit i = x.testBit (wire d m i) := by
  unfold exchange wire
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  unfold clearWire high at ok
  unfold high
  by_cases le : d ≤ i
  · have eq : d+(i-d) = i := by omega
    rw [eq]
    cases a : m.testBit i <;> cases b : m.testBit (i-d) <;>
      simp [le,a,b,Nat.add_comm d i] at ok ⊢ <;>
      cases x.testBit i <;> cases x.testBit (i-d) <;> cases x.testBit (i+d) <;> rfl
  · cases a : m.testBit i <;> simp [le,Nat.add_comm d i] <;>
      cases x.testBit i <;> cases x.testBit (i+d) <;> rfl

def sw0 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa
def sw1 : Nat := 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc
def sw2 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0
def sw3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00

def transpose16 (p : Nat) : Nat :=
  exchange (exchange (exchange (exchange p 15 sw0) 30 sw1) 60 sw2) 120 sw3

def route (i j : Nat) : Bool :=
  let a := 16*i+j
  let b := wire 120 sw3 a
  let c := wire 60 sw2 b
  let d := wire 30 sw1 c
  clearWire 120 sw3 a && clearWire 60 sw2 b && clearWire 30 sw1 c &&
    clearWire 15 sw0 d && (wire 15 sw0 d == 16*j+i)

set_option maxHeartbeats 1500000 in
theorem routes : ∀ i j : Fin 16, route i.val j.val = true := by decide +kernel

theorem transpose_bit (p : Nat) {i j : Nat} (hi : i < 16) (hj : j < 16) :
    (transpose16 p).testBit (16*i+j) = p.testBit (16*j+i) := by
  have h : route i j = true := routes ⟨i,hi⟩ ⟨j,hj⟩
  simp only [route,Bool.and_eq_true,beq_iff_eq] at h
  rw [transpose16,wire_bit _ _ _ _ h.1.1.1.1,wire_bit _ _ _ _ h.1.1.1.2,
    wire_bit _ _ _ _ h.1.1.2,wire_bit _ _ _ _ h.1.2,h.2]

end Multiplicidad.TablaCubica
