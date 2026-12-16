/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MultigrafoBinario

/-!
# Ecuación de paridad al contraer una arista

Al identificar el segundo extremo de una arista no lazo con el primero, toda palabra binaria válida se restringe a una palabra válida en el multigrafo contraído. El bit eliminado queda determinado por la ecuación de paridad en el segundo extremo. Recíprocamente, estas dos condiciones bastan porque toda función de vértices se descompone en una constante sobre los extremos y un múltiplo del indicador del segundo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La arista contraída debe tener extremos distintos. El vértice identificado queda aislado en el conjunto original de vértices y se mantienen los identificadores de las demás aristas.

## Main results

* `restore`: Descomposición de las funciones binarias tras identificar dos extremos
* `test_merged`: Lectura de las ecuaciones después de la identificación
* `test_spike`: Determinación del bit eliminado en el segundo extremo
* `valid_contract`: Equivalencia exacta de las condiciones de incidencia
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open scoped Classical
noncomputable section

variable {V E R : Type}

abbrev Rest (e : E) := {a : E // a ≠ e}

def omitEdge (e : E) (x : E → R) (a : Rest e) : R := x a.val

def merge (u v a : V) := if a = v then u else a

def contracted (G : Multi V E) (e : E) : Multi V (Rest e) where
  src a := merge (G.src e) (G.dst e) (G.src a.val)
  dst a := merge (G.src e) (G.dst e) (G.dst a.val)

def spike (v a : V) : ZMod 2 := if a = v then 1 else 0

theorem restore (u v : V) (f : V → ZMod 2) :
    (fun a => f (merge u v a)) + (fun a => (f u + f v) * spike v a) = f := by
  funext a
  by_cases eq : a = v
  · simp [eq,merge,spike,← add_assoc,ZModModule.add_self]
  simp [eq,merge,spike]

theorem merge_col (G : Multi V E) (e : E) (f : V → ZMod 2) :
    col G (fun a => f (merge (G.src e) (G.dst e) a)) e = 0 := by
  simp [col,merge,ZModModule.add_self]

variable [Fintype E] {G : Multi V E} {e : E}

def deletedBit (G : Multi V E) (e : E) (y : Rest e → ZMod 2) : ZMod 2 :=
  ∑ a, y a * col G (spike (G.dst e)) a.val

theorem test_merged (G : Multi V E) (e : E) (x : E → ZMod 2) (f : V → ZMod 2) :
    test G x (fun a => f (merge (G.src e) (G.dst e) a)) =
      test (contracted G e) (omitEdge e x) f := by
  rw [test,Fintype.sum_eq_add_sum_subtype_ne _ e,merge_col,mul_zero,zero_add]
  rfl

theorem test_spike (ne : G.src e ≠ G.dst e) (x : E → ZMod 2) :
    test G x (spike (G.dst e)) = x e + deletedBit G e (omitEdge e x) := by
  have one : col G (spike (G.dst e)) e = 1 := by simp [col,spike,ne]
  rw [test,Fintype.sum_eq_add_sum_subtype_ne _ e,one,mul_one]
  rfl

theorem valid_contract (ne : G.src e ≠ G.dst e) (x : E → ZMod 2) :
    Valid G x ↔ Valid (contracted G e) (omitEdge e x) ∧
      x e = deletedBit G e (omitEdge e x) := by
  constructor
  · intro h
    refine ⟨fun f => (test_merged G e x f).symm.trans (h _),?_⟩
    have eq := h (spike (G.dst e))
    rw [test_spike ne] at eq
    exact (eq_neg_of_add_eq_zero_left eq).trans (ZModModule.neg_eq_self _)
  · rintro ⟨h,eq⟩ f
    have hz : test G x (spike (G.dst e)) = 0 := by
      rw [test_spike ne,eq,ZModModule.add_self]
    rw [← restore (G.src e) (G.dst e) f,test_add,test_merged,test_scale,h f,hz,mul_zero,
      add_zero]

theorem bit_forced (ne : G.src e ≠ G.dst e) {x y : E → ZMod 2} (hx : Valid G x)
    (hy : Valid G y) (same : omitEdge e x = omitEdge e y) : x e = y e :=
  (((valid_contract ne x).mp hx).2.trans (congrArg (deletedBit G e) same)).trans
    ((valid_contract ne y).mp hy).2.symm

end

end Multiplicidad.Subdivision
