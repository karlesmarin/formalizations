/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Caminos18

/-!
# Cada paso de los dieciocho caminos pertenece al esquema de brazos y enlaces

Para parámetros naturales t y g, basta que una relación simétrica contenga
los conectores, los pasos de los brazos y los recorridos de los enlaces
largos y cortos indicados por el artículo. Se demuestra que contiene toda
adyacencia efectiva de la unión. No se afirma la inclusión recíproca ni se
usa aquí que la cintura sea grande.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de los órdenes y sus sustituciones al grafo simple de Caminos18.lean. Pruebas mediante cadenas de listas.

## Main results

* `lift_chain`: Todo tramo insertado respeta el esquema y los límites de los índices.
* `order_chain`: Cada orden completo es una cadena de la relación.
* `net_sub`: Inclusión de todas las adyacencias del grafo construido.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares Multiplicidad.Traza Point Site

/-- Aristas directas y recorridos completos que se permiten en el modelo. -/
structure Framework (t g : Nat) (R : Point → Point → Prop) : Prop where
  sym : ∀ {x y}, R x y → R y x
  simple : ∀ e ∈ plain, R (old e.1) (old e.2)
  long : ∀ e ∈ links, (old e.1 :: (cable g (.base e) ++ [old e.2])).IsChain R
  enter : ∀ k i, R (old (pole i)) (label k t (.left i 0))
  pair : ∀ k i j, j < 6*t+2 → R (label k t (.left i j)) (label k t (.right i j))
  next : ∀ k i j, j < 6*t+1 → R (label k t (.right i j)) (label k t (.left i (j+1)))
  cap : ∀ k i, (label k t (.left i 0) ::
    (cable g (.cap k i) ++ [label k t (.left i 1)])).IsChain R
  cross : ∀ k i j, j < 6*t → (label k t (.right i j) ::
    (cable g (.cross k i j) ++ [label k t (.left (!i) (j+2))])).IsChain R

variable {R : Point → Point → Prop} {t g : Nat}

theorem flip_chain (sym : ∀ {x y}, R x y → R y x)
    {x y : Point} {xs : List Point} (h : (x :: (xs ++ [y])).IsChain R) :
    (y :: (xs.reverse ++ [x])).IsChain R := by
  have q : (x :: (xs ++ [y])).reverse.IsChain R :=
    List.isChain_reverse.mpr (h.imp (fun _ _ h' => sym h'))
  simpa using q

theorem Framework.into_left (F : Framework t g R) (k : Fin 3)
    {a b h i : Bool} {j m : Nat} (hm : m < 6*t+2)
    (adj : Adj a b (.right h j) (.left i m)) :
    (label k t (.right h j) ::
      (gap k g (.right h j) (.left i m) ++ [label k t (.left i m)])).IsChain R := by
  simp only [Adj] at adj
  rcases adj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [gap, ite_true, List.nil_append, List.isChain_pair]
    by_cases on : bit a b i = true <;> simp only [on, ↓reduceIte] at hm ⊢
    · exact F.next k i j (by omega)
    · exact F.sym (F.pair k i j hm)
  · have ne : (!h) ≠ h := by cases h <;> decide
    simp only [gap, ite_eq_right ne]
    exact F.cross k h j (by omega)

theorem local_chain (F : Framework t g R) (k : Fin 3) {a b : Bool} {x y : Site}
    (hx : desired a b t x = 1) (hy : desired a b t y = 1) (adj : Adj a b x y) :
    (label k t x :: (gap k g x y ++ [label k t y])).IsChain R := by
  cases x <;> cases y
  · exact False.elim adj
  · rename_i i h m
    obtain ⟨rfl,rfl,_⟩ := adj
    simpa [gap, label] using F.enter k i
  · exact False.elim adj
  · rename_i h m i
    obtain ⟨rfl,rfl,_⟩ := adj
    simpa [gap, label] using F.sym (F.enter k i)
  · rename_i i m h j
    simp only [Adj] at adj
    rcases adj with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact F.cap k i
    · exact flip_chain F.sym (F.cap k i)
  · rename_i i m h j
    have hm : m < 6*t+2 := by simpa [desired] using hx
    have e := flip_chain F.sym (F.into_left k hm (flip_adj adj))
    by_cases ie : i = h
    · simpa [gap, ie] using e
    · simpa [gap, ie] using e
  · exact False.elim adj
  · rename_i h j i m
    have hm : m < 6*t+2 := by simpa [desired] using hy
    exact F.into_left k hm adj
  · exact False.elim adj

theorem lift_chain (F : Framework t g R) (k : Fin 3) (a b i : Bool) :
    (lifted k t g a b i).IsChain R := by
  exact insert_chain _ _ _ (matched a b t i).path (fun x hx y hy =>
    local_chain F k (available a b t i x hx) (available a b t i y hy))

theorem orient_chain (sym : ∀ {x y}, R x y → R y x)
    {x y : Nat} {xs : List Point} (h : (old x :: (xs ++ [old y])).IsChain R) :
    (old (edge x y).1 :: (orient x y xs ++ [old (edge x y).2])).IsChain R := by
  by_cases le : x ≤ y
  · simpa [edge, orient, Nat.min_eq_left le, Nat.max_eq_right le, le] using h
  · have lt := Nat.le_of_not_ge le
    simpa [edge, orient, Nat.min_eq_right lt, Nat.max_eq_left lt, le] using flip_chain sym h

theorem order_chain (F : Framework t g R) (c : Choice) : (order c t g).IsChain R := by
  apply expand_chain old (stitch c t g) F.sym
  intro e he
  have h := (((hamilton c).2.2.2).trans (partition c)).mem_iff.mp he
  simp only [List.mem_append] at h
  rcases h with (h|h)|h
  · simpa only [segment, stitch, ite_eq_left h] using F.long e h
  · simpa [segment, stitch_plain c t g e h] using F.simple e (other_edges c e h)
  · obtain ⟨k,i,rfl⟩ := replace_index c e h
    have sub := lift_chain F k (bitA c k) (bitB c k) i
    rw [lift_ends] at sub
    rw [segment, stitch_key]
    exact orient_chain F.sym sub

theorem net_sub (F : Framework t g R) {x y : Vert t g} (h : (net t g).Adj x y) :
    R x.val y.val := by
  rcases h with ⟨_,⟨c,u⟩ | ⟨c,u⟩⟩
  · exact uses_chain F.sym (order_chain F c) u
  · exact F.sym (uses_chain F.sym (order_chain F c) u)

end Multiplicidad.Montaje
