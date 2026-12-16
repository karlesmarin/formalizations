/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Interiores33

/-!
# Una elección exterior fija la firma de las nueve cadenas

Dos elecciones con las mismas cuotas y las mismas aristas fuera de la
subdivisión coinciden en los grados que inducen dentro de ésta. A lo
largo de cada una de las nueve cadenas, el indicador de discrepancia entre
ambas elecciones permanece constante. Ello incluye las cadenas cuyo
interior fuerza los dos bits. La aplicación al recuento por tableros
requiere fijar además la referencia de cada clase exterior.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de las cuotas enteras a los bits firmados, sin hipótesis de independencia entre cadenas.

## Main results

* `residual`: La cuota en la subdivisión se calcula descontando las aristas exteriores.
* `Grid.propagate`: La discrepancia entre dos elecciones es constante en una cadena.
* `Grid.by_front`: El exterior y los nueve bits iniciales determinan la elección.
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open SimpleGraph Multiplicidad.Cuota
open scoped Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {H : SimpleGraph V}
variable {S : ι → Finset (Sym2 V)} {E A B : Finset (Sym2 V)} {a b : ι}

def plays (A : Finset (Sym2 V)) (e : Sym2 V) : Bool := decide (e ∈ A)

theorem plays_iff (e : Sym2 V) : plays A e = plays B e ↔ (e ∈ A ↔ e ∈ B) := by
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [plays,ha,hb]

theorem residual (same : Same S) (outside : S a \ E = S b \ E) (x : V) :
    hits (S a ∩ E) x = hits (S b ∩ E) x := by
  have ha := divide (S a) E x
  have hb := divide (S b) E x
  rw [outside,(same a b x).1] at ha
  omega

theorem on_star (A E : Finset (Sym2 V)) (x : V) :
    hits (A ∩ E) x = ∑ e ∈ Cuota.star E x, (plays A e).toNat := by
  have equivalent : Cuota.star (A ∩ E) x = (Cuota.star E x).filter (fun e => e ∈ A) := by
    ext e
    simp only [Cuota.star,Finset.mem_filter,Finset.mem_inter]
    tauto
  unfold hits
  rw [equivalent]
  have ww (e : Sym2 V) : (plays A e).toNat = if e ∈ A then 1 else 0 := by
    by_cases h : e ∈ A <;> simp [plays,h]
  simp only [ww,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem xor_link : ∀ a b c d : Bool,
    a.toNat + b.toNat = c.toNat + d.toNat → (a ^^ c) = (b ^^ d) := by decide

theorem link_diff (same : Same S) (outside : S a \ E = S b \ E)
    {e f : Sym2 V} (h : Link E e f) :
    (plays (S a) e ^^ plays (S b) e) = (plays (S a) f ^^ plays (S b) f) := by
  obtain ⟨ne,x,hx⟩ := h
  have q := residual same outside x
  rw [on_star,on_star,hx] at q
  exact xor_link _ _ _ _ (by simpa [ne] using q)

theorem constant_chain {α : Type} (f : α → Bool) (xs : List α)
    (h : xs.IsChain (fun e u => f e = f u)) : ∀ e ∈ xs, ∀ u ∈ xs, f e = f u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨xy,tail⟩ := List.isChain_cons_cons.mp h
      have fixed : ∀ z ∈ x::y::ys, f z = f y := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact xy
        · exact ih tail z hz y (List.mem_cons_self ..)
      exact fun _ he _ hu => (fixed _ he).trans (fixed _ hu).symm

theorem Grid.propagate (D : Grid H) (same : Same S) (outside : S a \ D.used = S b \ D.used)
    (i j : Fin 3) {e : Sym2 V} (mem : e ∈ D.line i j) :
    (plays (S a) e ^^ plays (S b) e) =
      (plays (S a) (D.first i j) ^^ plays (S b) (D.first i j)) :=
  constant_chain (fun f => plays (S a) f ^^ plays (S b) f) (D.way i j).edges
    ((D.on_chain i j).imp (fun _ _ h => link_diff same outside h))
    e (List.mem_toFinset.mp mem) _ (List.mem_toFinset.mp (D.first_mem i j).1)

theorem Grid.by_front (D : Grid H) (same : Same S) (outside : S a \ D.used = S b \ D.used)
    (front : ∀ i j, plays (S a) (D.first i j) = plays (S b) (D.first i j)) :
    S a = S b := by
  ext e
  by_cases mem : e ∈ D.used
  · obtain ⟨i,j,h⟩ := (D.mem_used e).mp mem
    have q := D.propagate same outside i j h
    rw [front] at q
    apply (plays_iff e).mp
    simpa using q
  · have eq := Finset.ext_iff.mp outside e
    simpa [mem] using eq

end

end Multiplicidad.Subdivision
