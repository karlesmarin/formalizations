/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Firma33
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotasFirmadas

/-!
# Cada elección exterior admite a lo sumo seis configuraciones

A cada selección sobre la subdivisión se le asigna el tablero de sus
nueve bits iniciales. Con el exterior fijado, las cuotas residuales del
polo izquierdo fijan las sumas por filas y las del derecho fijan las
sumas de columna tras aplicar las firmas obtenidas de una referencia.
Al ser inyectivas las elecciones por aristas, el recuento por tableros
de CuotasFirmadas se aplica sin suponer independencia de las cadenas.
Falta limitar por el rango el número de elecciones exteriores.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Traslado de un modelo de tablero binario a subdivisiones reales con vértices interiores.

## Main results

* `Grid.ends_in_fiber`: Un único patrón de complementos por exterior.
* `Grid.six_in_fiber`: A lo sumo seis elecciones para cada exterior fijado.
* `Grid.six_per_outside`: Seis veces el número de exteriores acota el tamaño de la familia.
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open SimpleGraph Multiplicidad.Cuota Multiplicidad.CuotasFirmadas
open scoped Classical
noncomputable section

variable {V ι : Type} [DecidableEq V] {H : SimpleGraph V}
variable {S : ι → Finset (Sym2 V)} {a b : ι}

def triple (u : Fin 3 → Bool) : Bits := (u 0,u 1,u 2)
def board (f : Fin 3 → Fin 3 → Bool) : Board := (triple (f 0),triple (f 1),triple (f 2))
def totals (u : Fin 3 → Nat) : Counts := (u 0,u 1,u 2)

theorem triple_sum (u : Fin 3 → Bool) : wt (triple u) = ∑ i, (u i).toNat := by
  have eq : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [eq]
  simp [wt,triple,add_assoc]

theorem board_read {f g : Fin 3 → Fin 3 → Bool} (h : board f = board g) :
    ∀ i j, f i j = g i j := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  simp only [board,triple,Prod.mk.injEq] at h
  intro i j
  rcases all i with rfl|rfl|rfl <;> rcases all j with rfl|rfl|rfl <;> tauto

def Grid.front (D : Grid H) (A : Finset (Sym2 V)) :=
  board (fun i j => plays A (D.first i j))
def Grid.back (D : Grid H) (A : Finset (Sym2 V)) :=
  board (fun i j => plays A (D.last i j))
def Grid.sign (D : Grid H) (A : Finset (Sym2 V)) :=
  board (fun i j => plays A (D.first i j) ^^ plays A (D.last i j))

theorem Grid.row_totals (D : Grid H) (A : Finset (Sym2 V)) :
    rows (D.front A) = totals (fun i => hits (A ∩ D.used) (D.left i)) := by
  have eq (i : Fin 3) : wt (triple (fun j => plays A (D.first i j))) =
      hits (A ∩ D.used) (D.left i) := by
    rw [triple_sum,on_star,D.at_left,Finset.sum_image (D.first_inj i).injOn]
  exact Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2))

theorem Grid.col_totals (D : Grid H) (A : Finset (Sym2 V)) :
    rows (transpose (D.back A)) = totals (fun j => hits (A ∩ D.used) (D.right j)) := by
  have eq (j : Fin 3) : wt (triple (fun i => plays A (D.last i j))) =
      hits (A ∩ D.used) (D.right j) := by
    rw [triple_sum,on_star,D.at_right,Finset.sum_image (D.last_inj j).injOn]
  exact Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2))

theorem xor_reverse : ∀ a b c d : Bool,
    (c ^^ d) = (a ^^ b) → (a ^^ (b ^^ d)) = c := by decide

theorem Grid.ends_in_fiber (D : Grid H) (same : Same S)
    (out : S a \ D.used = S b \ D.used) :
    arrival (D.front (S a)) (D.sign (S b)) = D.back (S a) := by
  change board (fun i j => plays (S a) (D.first i j) ^^
    (plays (S b) (D.first i j) ^^ plays (S b) (D.last i j))) = _
  apply congrArg board
  funext i j
  exact xor_reverse _ _ _ _ (D.propagate same out i j (D.last_mem i j).1)

theorem Grid.six_in_fiber (D : Grid H) (same : Same S) (inj : Function.Injective S)
    (s : Finset ι) (b : ι) (out : ∀ a ∈ s, S a \ D.used = S b \ D.used) : s.card ≤ 6 := by
  apply six_patterns s (fun a => D.front (S a)) (D.sign (S b))
    (rows (D.front (S b))) (rows (transpose (D.back (S b))))
  · intro a ha
    rw [D.row_totals,D.row_totals]
    exact congrArg totals (funext fun _ => residual same (out _ ha) _)
  · intro a ha
    rw [columns,D.ends_in_fiber same (out _ ha),D.col_totals,D.col_totals]
    exact congrArg totals (funext fun _ => residual same (out _ ha) _)
  · intro a ha c hc eq
    exact inj (D.by_front same ((out _ ha).trans (out _ hc).symm) (board_read eq))

variable [Fintype ι]

def Grid.exteriors (D : Grid H) (S : ι → Finset (Sym2 V)) :=
  Finset.univ.image (fun a => S a \ D.used)

theorem Grid.six_per_outside (D : Grid H) (same : Same S) (inj : Function.Injective S) :
    Fintype.card ι ≤ 6 * (D.exteriors S).card := by
  let ext (a : ι) := S a \ D.used
  have ht : Set.MapsTo ext (Finset.univ : Finset ι) (D.exteriors S) :=
    fun a ha => Finset.mem_image_of_mem _ ha
  rw [← Finset.card_univ,Finset.card_eq_sum_card_fiberwise ht]
  calc
    _ ≤ ∑ _e ∈ D.exteriors S, (6 : Nat) := by
      refine Finset.sum_le_sum ?_
      intro e he
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp he
      apply D.six_in_fiber same inj _ b
      exact fun _ ha => (Finset.mem_filter.mp ha).2
    _ = _ := by simp [Nat.mul_comm]

end

end Multiplicidad.Subdivision
