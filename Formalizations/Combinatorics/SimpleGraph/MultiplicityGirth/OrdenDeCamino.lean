/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Init

/-!
# Recuperación del orden de un camino a partir de sus aristas

Dos listas de vértices sin repeticiones, con el mismo primer vértice, quedan
determinadas por el mismo conjunto de parejas consecutivas sin orientación.
Se permite la lista vacía. La conclusión solo concierne a caminos, no identifica
representantes de ciclos con punto inicial arbitrario. Se aplica a los caminos
obtenidos al abrir una conexión común.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. La demostración elimina el primer vértice y compara las colas sin usar multiplicidad de aristas.

## Main results

* `unique_order`: Igualdad de las listas simples al fijar el primer vértice y todas las aristas sin orientación.
-/

@[expose] public section

namespace Multiplicidad.Traza

variable {V : Type}

def Uses (u v : V) : List V → Prop
  | [] => False
  | [_] => False
  | x :: y :: zs => (u=x ∧ v=y) ∨ (u=y ∧ v=x) ∨ Uses u v (y::zs)

theorem used_mem {u v : V} {xs : List V} (h : Uses u v xs) : u ∈ xs ∧ v ∈ xs := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    cases xs with
    | nil => exact False.elim h
    | cons y ys =>
      rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | rest)
      · simp
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih rest).1, List.mem_cons_of_mem _ (ih rest).2⟩

theorem peel {x : V} {xs : List V} (hn : (x::xs).Nodup) (u v : V) :
    Uses u v xs ↔ Uses u v (x::xs) ∧ u ≠ x ∧ v ≠ x := by
  have hn' := (List.nodup_cons.mp hn).1
  cases xs with
  | nil => simp [Uses]
  | cons y ys =>
    constructor
    · intro h
      exact ⟨Or.inr (Or.inr h), fun e => hn' (e ▸ (used_mem h).1),
        fun e => hn' (e ▸ (used_mem h).2)⟩
    · rintro ⟨h,hu,hv⟩
      rcases h with (a | b | c)
      · exact (hu a.1).elim
      · exact (hv b.2).elim
      · exact c

theorem first_neighbour {x y : V} {xs : List V} (h : Uses x y (x::xs))
    (hn : (x::xs).Nodup) : xs.head? = some y := by
  have hx := (List.nodup_cons.mp hn).1
  cases xs with
  | nil => exact False.elim h
  | cons z zs =>
    rcases h with (a | b | c)
    · exact congrArg some a.2.symm
    · exact (hx (List.mem_cons.mpr (Or.inl b.1))).elim
    · exact (hx (used_mem c).1).elim

theorem unique_order {xs ys : List V} (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : xs.head? = ys.head?) (he : ∀ u v, Uses u v xs ↔ Uses u v ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hd
    | cons y ys =>
      have : x = y := Option.some.inj hd
      subst y
      have hh : xs.head? = ys.head? := by
        cases xs with
        | nil =>
          cases ys with
          | nil => rfl
          | cons z zs => exact False.elim ((he x z).mpr (Or.inl ⟨rfl,rfl⟩))
        | cons z zs => exact (first_neighbour ((he x z).mp (Or.inl ⟨rfl,rfl⟩)) hy).symm
      have rest (u v : V) : Uses u v xs ↔ Uses u v ys := by
        rw [peel hx, peel hy, he u v]
      exact congrArg (List.cons x) (ih (List.nodup_cons.mp hx).2
        (List.nodup_cons.mp hy).2 hh rest)

end Multiplicidad.Traza
