/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenPareja
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Longitudes y coste total de la construcción de dos recorridos

Para los r=h+e_h pares de puertos, los enlaces tienen longitud
g−r, con una unidad adicional en índices pares en el caso impar
excepcional. Si p=1, el índice 0 guarda los dos puertos terminales
sin unirlos. Por ello se le asigna longitud contable uno y se excluye
su arista. Se comprueba que la suma de las poblaciones de las r
columnas coincide con el objetivo. La realización hamiltoniana se
trata por separado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Recuento exacto de puertos e interiores del testigo, incluidos todos los índices especiales.

## Main results

* `width_pos`: Longitud contable positiva en cada columna.
* `width_live`: Longitud efectiva de cada enlace no omitido.
* `column_sum`: Población total igual al valor propuesto.
-/

@[expose] public section

namespace Multiplicidad.Pareja

abbrev exceptional (g : Nat) : Prop := g%2 = 1 ∧ correction (half g) = 1

def extendAt (g i : Nat) : Nat := if exceptional g ∧ i%2 = 0 then 1 else 0

def width (g p i : Nat) : Nat :=
  if i < p then 1 else g-pairs g+extendAt g i

variable {g p i n : Nat}

theorem width_pos (hg : 3 ≤ g) (p i : Nat) : 0 < width g p i := by
  have a := (pairs_spec hg).2.1
  unfold width
  split <;> omega

theorem width_live (g : Nat) (hi : p ≤ i) :
    width g p i = g-pairs g+extendAt g i := by
  simp [width,hi.not_gt]

theorem even_count (g n : Nat) :
    (∑ i ∈ Finset.range n, extendAt g i) = if exceptional g then (n+1)/2 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : exceptional g
    · simp [extendAt,exceptional,h.1,h.2]
      split <;> omega
    · simp [extendAt,h]

theorem column_prefix (g : Nat) (hp : p ≤ 1) (hn : p ≤ n) :
    (∑ i ∈ Finset.range n, (width g p i+1)) + p*(g-pairs g) + p*extendAt g 0 =
      n+p+n*(g-pairs g)+(∑ i ∈ Finset.range n, extendAt g i) := by
  induction n with
  | zero =>
    have : p = 0 := by omega
    simp [this]
  | succ n ih =>
    by_cases h : p ≤ n
    · rw [Finset.sum_range_succ,Finset.sum_range_succ,width_live g h,Nat.succ_mul]
      have := ih h
      omega
    · have a : n = 0 := by omega
      have b : p = 1 := by omega
      simp [a,b,width]

theorem column_sum (hg : 3 ≤ g) (hp : p ≤ 1) :
    (∑ i ∈ Finset.range (pairs g), (width g p i+1)) = value g p := by
  have pr : p ≤ pairs g := by have := (pairs_spec hg).1; omega
  have h := column_prefix g hp pr
  rw [even_count] at h
  have a := congrArg (fun z => z*(g-pairs g)) (Nat.sub_add_cancel pr)
  rw [Nat.add_mul] at a
  rw [← construction_order hg hp (r := pairs g) rfl]
  by_cases e : exceptional g
  · have j : pairs g = half g+1 := by simp [pairs,e.2]
    simp [extendAt,exceptional,e.1,e.2] at h
    have d : extra g p = half g/2+1-p := by simp [extra,e.1,e.2]
    omega
  · have t : extra g p = 0 := by
      unfold extra
      split
      · exact False.elim (e ‹_›)
      · rfl
    simp [extendAt,e] at h
    omega

end Multiplicidad.Pareja
