/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Claves18
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Los dieciocho órdenes completos tras alargar y subdividir

Se sustituyen seis aristas de cada selección finita por los recorridos
locales y se subdividen los cinco enlaces anteriores. Para todo t y g,
cada orden resultante es una permutación de la misma lista sin repeticiones.
Los extremos son 4 y 7 del núcleo y los dieciocho conjuntos de pasos sin
orientación son distintos. Con t = (g+15)/24, redondeado hacia abajo, se
obtiene además la cota exacta de orden. Los lemas de esta fuente no afirman
la cintura de la unión ni la cota inferior extremal.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Prueba simbólica del montaje por sustitución. La única enumeración finita utilizada es la que describe las elecciones del núcleo.

## Main results

* `perm_population`: El recorrido sustituido visita todos los vértices exactamente una vez.
* `open_path`: Extremos comunes y ausencia de repeticiones, para los dieciocho órdenes.
* `distinct`: Inyectividad de los conjuntos de pasos no orientados.
* `length_bound`: Cota del orden tras la sustitución completa.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Semilla Multiplicidad.Pares Multiplicidad.Traza Point

def orient (x y : Nat) (l : List Point) := if x ≤ y then l else l.reverse

def extraList (c : Choice) (t g : Nat) (k : Fin 3) (i : Bool) :=
  orient (oldW k i) (target k i (act c k i)) (inside k t g (bitA c k) (bitB c k) i)

def stitch (c : Choice) (t g : Nat) (e : Edge) : List Point :=
  if e ∈ links then cable g (.base e)
  else match lookup e with
  | none => []
  | some (k,i) => extraList c t g k i

def order (c : Choice) (t g : Nat) := expand old (stitch c t g) (route c)

theorem stitch_key (c : Choice) (t g : Nat) (k : Fin 3) (i : Bool) :
    stitch c t g (keyed c k i) = extraList c t g k i := by
  simp [stitch, keyed, (decode_key k i (act c k i)).1, (decode_key k i (act c k i)).2]

theorem stitch_plain (c : Choice) (t g : Nat) (e : Edge) (h : e ∈ stays c) :
    stitch c t g e = [] := by
  obtain ⟨hl,hn⟩ := plain_decode e (other_edges c e h)
  simp [stitch, hl, hn]

theorem count_pair (c : Choice) (t g : Nat) (k : Fin 3) (v : Point) :
    (stitch c t g (keyed c k false)).count v + (stitch c t g (keyed c k true)).count v =
      (part k t g).count v := by
  rw [stitch_key, stitch_key, part_count, ← interiors k t g (bitA c k) (bitB c k)]
  unfold extraList orient
  split <;> split <;> simp only [List.count_reverse]

theorem sum_spine (c : Choice) (t g : Nat) (v : Point) :
    (links.map (fun e => (stitch c t g e).count v)).sum = (spine g).count v := by
  have eq : links.map (fun e => (stitch c t g e).count v) =
      links.map (fun e => (cable g (.base e)).count v) := by
    apply List.map_congr_left
    intro e he
    simp [stitch, he]
  rw [eq, spine]
  induction links with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]

theorem sum_stays (c : Choice) (t g : Nat) (v : Point) :
    ((stays c).map (fun e => (stitch c t g e).count v)).sum = 0 := by
  have gen (l : List Edge) (h : ∀ e ∈ l, stitch c t g e = []) :
      (l.map (fun e => (stitch c t g e).count v)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      simp only [List.map_cons, List.sum_cons, rest, h x (by simp), List.count_nil, Nat.add_zero]
  exact gen _ (stitch_plain c t g)

theorem sum_replaced (c : Choice) (t g : Nat) (v : Point) :
    ((toReplace c).map (fun e => (stitch c t g e).count v)).sum =
    (part 0 t g).count v + (part 1 t g).count v + (part 2 t g).count v := by
  simp only [toReplace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h₀ := count_pair c t g 0 v
  have h₁ := count_pair c t g 1 v
  have h₂ := count_pair c t g 2 v
  omega

theorem perm_population (c : Choice) (t g : Nat) :
    (order c t g).Perm (population t g) := by
  apply List.perm_iff_count.mpr
  intro v
  have perm := (hamilton c).2.2.2.trans (partition c)
  have pay := (perm.map (fun e => (stitch c t g e).count v)).sum_eq
  rw [order, expand_count, ((hamilton c).1.map old).count_eq, pay]
  simp only [population, List.map_append, List.sum_append, List.count_append,
    sum_spine, sum_stays, sum_replaced]
  omega

theorem open_path (c : Choice) (t g : Nat) :
    (order c t g).head? = some (old 4) ∧ (order c t g).getLast? = some (old 7) ∧
    (order c t g).Nodup := by
  have ends := endpoints old (stitch c t g) (route c)
  rw [(hamilton c).2.1, (hamilton c).2.2.1] at ends
  exact ⟨ends.1,ends.2,(perm_population c t g).nodup_iff.mpr (population_nodup t g)⟩

def back : Point → Option Nat
  | old n => some n
  | _ => none

theorem fresh (c : Choice) (t g : Nat) (e : Edge) :
    (stitch c t g e).filterMap back = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro v hv
  unfold stitch at hv
  split at hv
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    rfl
  · cases h : lookup e with
    | none => simp [h] at hv
    | some val =>
      obtain ⟨k,i⟩ := val
      have loc : v ∈ inside k t g (bitA c k) (bitB c k) i := by
        simp only [h,extraList,orient] at hv
        split at hv <;> simpa using hv
      cases v with
      | old n => exact (free_of_old _ _ _ _ _ _ _ loc).elim
      | aux _ _ | mid _ _ => rfl

theorem distinct (t g : Nat) :
    Function.Injective (fun c : Choice => fun u v => Uses u v (order c t g)) := by
  intro c d h
  have same (u v : Point) : Uses u v (order c t g) ↔ Uses u v (order d t g) :=
    Iff.of_eq (congrFun (congrFun h u) v)
  have base : route c = route d :=
    different old (stitch c t g) (stitch d t g) back (fun _ => rfl)
      (open_path c t g).2.2 (open_path d t g).2.2
      ((hamilton c).2.1.trans (hamilton d).2.1.symm)
      (fun e _ => fresh c t g e) (fun e _ => fresh d t g e) same
  apply eighteen
  exact congrArg (fun l : List Nat => fun e => e ∈ edges l) base

theorem length_bound (c : Choice) {g : Nat} (hg : 3 ≤ g) :
    let n := (order c ((g+15)/24) g).length
    3*g*g ≤ 4*n ∧ 4*n ≤ 3*g*g + 172*g := by
  have len := (perm_population c ((g+15)/24) g).length_eq.trans (population_length g)
  dsimp only
  rw [len]
  exact Orden.order_bounds hg

end Multiplicidad.Montaje
