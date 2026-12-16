/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TransponerCubica

/-!
# Comprobador de las ramas de una cobertura de grafos cúbicos

La matriz A de un patrón ocupa 256 bits y el número de vértices usados, los cinco siguientes. Cada paso añade una arista junto al pivote u. Un hijo puede comparar sus índices mediante una permutación de dígitos en base dieciséis. La tabla de hijos pertenece al nivel siguiente, con una arista más. Al agotarse las ramas propuestas se comprueba que todo índice antiguo omitido sea imposible y que se haya cubierto también la posibilidad de uno nuevo. Este archivo especifica las operaciones y controla el paso inicial. Su interpretación en términos de grafos se prueba por separado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Rutina del piloto autorizado para los rangos siete y nueve. No usa evaluación nativa. El cálculo de una fila no basta para cubrir la colección.

## Main results

* `first_check`: Control del primer paso, del patrón vacío a la primera arista.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

def mask (n : Nat) : Nat := (1 <<< n) - 1

def row (p i : Nat) : Nat := (p >>> (16*i)) &&& 65535

def atNibble (p i : Nat) : Nat := (p >>> (4*i)) &&& 15

def offered (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => offered p k ||| (1 <<< atNibble p k)

def permRows (p a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => permRows p a k ||| (row a (atNibble p k) <<< (16*k))

def permute (k p a : Nat) : Nat := permRows p (transpose16 (permRows p a k)) k

def equalUpTo (k p a b : Nat) : Bool :=
  if p == 0 then a == b else offered p k == mask k && permute k p a == b

def eraseBit (x : Nat) : Nat := x &&& (x-1)

def three (x : Nat) : Bool := eraseBit (eraseBit x) != 0

def closeRows (a u c : Nat) : Nat → Bool
  | 0 => true
  | v+1 =>
    let x := row a u
    let y := row a v
    (c.testBit v || u == v || x.testBit v || (x &&& y != 0) || three y) &&
      closeRows a u c v

def attach (a u v : Nat) : Nat :=
  a ||| (1 <<< (16*u+v)) ||| (1 <<< (16*v+u))

inductive Sheet where
  | one (entry : Nat)
  | join (even odd : Sheet)

def item : Sheet → Nat → Nat
  | .one z, _ => z
  | .join l r, i => if i%2 == 0 then item l (i/2) else item r (i/2)

def scan (f : Nat → Bool) : Sheet → Bool
  | .one z => f z
  | .join l r => scan f l && scan f r

def matrix (z : Nat) : Nat := z &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def used (z : Nat) : Nat := (z >>> 256) &&& 31
def script (z : Nat) : Nat := z >>> 261

def freshSize (k u : Nat) : Nat := max k (u+1)

def goodChild (n t a u z : Nat) (s : Sheet) : Bool :=
  let v := z &&& 15
  let k := freshSize t v
  let e := item s ((z >>> 4) &&& 65535)
  let p := (z >>> 20) &&& 0xffffffffffffffff
  v < n && v ≤ t && used e == k && equalUpTo k p (attach a u v) (matrix e)

def visit (n t a u : Nat) (s : Sheet) : Nat → Nat → Nat → Bool
  | 0, _, c => (t == n || c.testBit t) && closeRows a u c t
  | count+1, z, c => goodChild n t a u z s &&
      visit n t a u s count (z >>> 84) (c ||| (1 <<< (z &&& 15)))

def branch (n : Nat) (s : Sheet) (z : Nat) : Bool :=
  let a := matrix z
  let k := used z
  let x := script z
  let u := x &&& 15
  u < n && u ≤ k && !three (row a u) &&
    visit n (freshSize k u) a u s ((x >>> 4) &&& 15) (x >>> 8) 0

theorem first_check : branch 12 (.one (0x10002 ||| (2 <<< 256))) (0x110 <<< 261) = true := by
  decide +kernel

end Multiplicidad.TablaCubica
