/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# El límite de seis patrones con signos por selección exterior

Una tabla binaria de tres por tres tiene sumas prescritas en las filas. Las sumas por
columnas se prescriben después de complementar sus casillas según una máscara arbitraria.
La cuenta admite además casillas ya forzadas. Se demuestra el máximo seis por selección
exterior y el máximo tres si la primera columna de llegada es constante, usando la tabla
transpuesta. Las columnas pueden numerarse empezando por la que se quiera fijar. El paso
gráfico que suministra la subdivisión, la inyectividad y el rango exterior es una hipótesis
del teorema de aplicación, no una consecuencia de la cuenta local.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Se reduce la cuenta a 64 pares de centros de cubo y nueve pares de índices. Las comprobaciones finitas se reducen en el núcleo de Lean.

## Main results

* `six_patterns`: Cota para cualquier subconjunto de las tablas compatibles.
* `three_patterns`: Cota para una fila fija de la tabla transpuesta.
* `exterior_bound`: Cota total si cada exterior determina las cuotas y las máscaras.
* `first_column_fixed`: El máximo tres para una columna extrema en la orientación original.
* `six_attained, three_attained`: Testigos explícitos de ambos máximos.
-/

@[expose] public section

namespace Multiplicidad.CuotasFirmadas

abbrev Bits := Bool × Bool × Bool
abbrev Counts := ℕ × ℕ × ℕ
abbrev Board := Bits × Bits × Bits

def wt (a : Bits) : ℕ := a.1.toNat + a.2.1.toNat + a.2.2.toNat

def mask (x d : Bits) : Bits :=
  (x.1 ^^ d.1, x.2.1 ^^ d.2.1, x.2.2 ^^ d.2.2)

def rows (x : Board) : Counts := (wt x.1, wt x.2.1, wt x.2.2)

def transpose (x : Board) : Board :=
  ((x.1.1, x.2.1.1, x.2.2.1),
   (x.1.2.1, x.2.1.2.1, x.2.2.2.1),
   (x.1.2.2, x.2.1.2.2, x.2.2.2.2))

def arrival (x d : Board) : Board :=
  (mask x.1 d.1, mask x.2.1 d.2.1, mask x.2.2 d.2.2)

def columns (x d : Board) : Counts := rows (transpose (arrival x d))

/-- Las palabras de un peso dado quedan en una esfera de radio uno.
    Para pesos cero y tres la esfera contiene palabras adicionales. -/
def centre : ℕ → Bits
  | 0 => (true, false, false)
  | 1 => (false, false, false)
  | 2 => (true, true, true)
  | _ => (false, true, true)

def idx (x : Bits) : Fin 3 :=
  let u := centre (wt x)
  if x.1 != u.1 then 0 else if x.2.1 != u.2.1 then 1 else 2

def toggle (u : Bits) (i : Fin 3) : Bits :=
  if i = 0 then (!u.1, u.2.1, u.2.2)
  else if i = 1 then (u.1, !u.2.1, u.2.2)
  else (u.1, u.2.1, !u.2.2)

theorem read_row : ∀ x : Bits, toggle (centre (wt x)) (idx x) = x := by decide

theorem read_signed : ∀ x d : Bits, toggle (mask (centre (wt x)) d) (idx x) = mask x d := by
  decide

theorem idx_identifies {x y : Bits} (a : wt x = wt y) (b : idx x = idx y) :
    x = y := by
  have h := read_row x
  rw [a, b, read_row] at h
  exact h.symm

def majority (c : Counts) : Bits := (decide (2 ≤ c.1), decide (2 ≤ c.2.1), decide (2 ≤ c.2.2))

/-- Los dos primeros bits no pueden ser ambos minoritarios. -/
def separate (a b : Bits) : Bool :=
  !(a.1 && b.1 || a.2.1 && b.2.1 || a.2.2 && b.2.2)

def places (u v : Bits) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun ij => separate (toggle u ij.1) (toggle v ij.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem places_six : ∀ u v : Bits, (places u v).card ≤ 6 := by
  decide +kernel

theorem two_minorities :
    ∀ x y z : Bool, ∀ a b c : Bool,
      let m := decide (2 ≤ wt (x ^^ a, y ^^ b, z ^^ c))
      ((x ^^ (a ^^ m)) && (y ^^ (b ^^ m))) = false := by
  decide

theorem distinct_positions (x d : Board) :
    separate (mask x.1 (mask d.1 (majority (columns x d))))
      (mask x.2.1 (mask d.2.1 (majority (columns x d)))) = true := by
  have allfalse : ∀ a b c : Bool, a = false → b = false → c = false →
      (!(a || b || c)) = true := by decide
  apply allfalse
  · exact two_minorities x.1.1 x.2.1.1 x.2.2.1 d.1.1 d.2.1.1 d.2.2.1
  · exact two_minorities x.1.2.1 x.2.1.2.1 x.2.2.2.1 d.1.2.1 d.2.1.2.1 d.2.2.2.1
  · exact two_minorities x.1.2.2 x.2.1.2.2 x.2.2.2.2 d.1.2.2 d.2.1.2.2 d.2.2.2.2

theorem bit_end : ∀ a b z u v w z' : Bool,
    wt (a ^^ u, b ^^ v, z ^^ w) = wt (a ^^ u, b ^^ v, z' ^^ w) → z = z' := by
  decide

theorem last_forced {x y d : Board} (c : columns x d = columns y d)
    (h : x.1 = y.1) (j : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨x₁, x₂, x₃⟩
  rcases y with ⟨y₁, y₂, y₃⟩
  change x₁ = y₁ at h
  change x₂ = y₂ at j
  subst y₁; subst y₂
  simp only [columns, rows, transpose, arrival, mask, Prod.mk.injEq] at c
  have hz : x₃ = y₃ := Prod.ext (bit_end _ _ _ _ _ _ _ c.1)
    (Prod.ext (bit_end _ _ _ _ _ _ _ c.2.1) (bit_end _ _ _ _ _ _ _ c.2.2))
  rw [hz]

theorem identify {x y d : Board} (r : rows x = rows y)
    (c : columns x d = columns y d)
    (i : idx x.1 = idx y.1) (j : idx x.2.1 = idx y.2.1) : x = y :=
  last_forced c (idx_identifies (congrArg Prod.fst r) i)
    (idx_identifies (congrArg (fun u : Counts => u.2.1) r) j)

variable {α : Type}

theorem six_patterns (s : Finset α) (table : α → Board) (d : Board) (r c : Counts)
    (hr : ∀ a ∈ s, rows (table a) = r)
    (hc : ∀ a ∈ s, columns (table a) d = c)
    (hi : Set.InjOn table (s : Set α)) : s.card ≤ 6 := by
  let u := mask (centre r.1) (mask d.1 (majority c))
  let v := mask (centre r.2.1) (mask d.2.1 (majority c))
  let code := fun a => (idx (table a).1, idx (table a).2.1)
  apply Nat.le_trans _ (places_six u v)
  apply Finset.card_le_card_of_injOn code
  · intro a ha
    change code a ∈ places u v
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [code, u, v]
    rw [← hr a ha, ← hc a ha]
    simp only [rows, read_signed]
    exact distinct_positions (table a) d
  · intro a ha b hb he
    apply hi ha hb
    exact identify ((hr a ha).trans (hr b hb).symm) ((hc a ha).trans (hc b hb).symm)
      (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem extreme : ∀ x y : Bits, wt x = wt y → (wt x = 0 ∨ wt x = 3) → x = y := by
  decide

theorem three_patterns (s : Finset α) (table : α → Board) (d : Board) (r c : Counts)
    (hr : ∀ a ∈ s, rows (table a) = r)
    (hc : ∀ a ∈ s, columns (table a) d = c)
    (hi : Set.InjOn table (s : Set α)) (fixed : r.1 = 0 ∨ r.1 = 3) :
    s.card ≤ 3 := by
  rw [← Fintype.card_fin 3, Fintype.card]
  apply Finset.card_le_card_of_injOn (fun a => idx (table a).2.1)
  · intro a _
    exact Finset.mem_univ _
  · intro a ha b hb he
    have ra : wt (table a).1 = r.1 := congrArg Prod.fst (hr a ha)
    have rb : wt (table b).1 = r.1 := congrArg Prod.fst (hr b hb)
    have h := extreme _ _ (ra.trans rb.symm) (by rw [ra]; exact fixed)
    apply hi ha hb
    exact identify ((hr a ha).trans (hr b hb).symm) ((hc a ha).trans (hc b hb).symm)
      (congrArg idx h) he

/-- El exterior y el patrón completo determinan un elemento de la familia.
    Toda restricción adicional de cadenas forzadas solo reduce cada fibra. -/
theorem exterior_bound {E : Type} [Fintype E] (s : Finset α)
    (ext : α → E) (table : α → Board) (d : E → Board) (r c : E → Counts)
    (hr : ∀ a ∈ s, rows (table a) = r (ext a))
    (hc : ∀ a ∈ s, columns (table a) (d (ext a)) = c (ext a))
    (hi : ∀ a ∈ s, ∀ b ∈ s, ext a = ext b → table a = table b → a = b)
    (rank : ℕ) (bound : Fintype.card E ≤ 2^(rank-4)) :
    s.card ≤ 6 * 2^(rank-4) := by
  classical
  have ht : Set.MapsTo ext (s : Set α) (Finset.univ : Finset E) :=
    fun a _ => Finset.mem_univ (ext a)
  rw [Finset.card_eq_sum_card_fiberwise ht]
  calc
    _ ≤ ∑ _e : E, (6 : ℕ) := by
      refine Finset.sum_le_sum ?_
      intro e _
      apply six_patterns _ table (d e) (r e) (c e)
      · intro a ha
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp ha
        rw [hr a hs, he]
      · intro a ha
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp ha
        rw [← he, hc a hs]
      · intro a ha b hb hx
        obtain ⟨ha', ea⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb', eb⟩ := Finset.mem_filter.mp hb
        exact hi a ha' b hb' (ea.trans eb.symm) hx
    _ = 6 * Fintype.card E := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ bound

theorem twice_masked : ∀ x d : Bits, mask (mask x d) d = x := by decide

theorem undo (x d : Board) :
    columns (transpose (arrival x d)) (transpose d) = rows x := by
  have eq : transpose (arrival (transpose (arrival x d)) (transpose d)) =
      arrival (arrival x d) d := rfl
  unfold columns
  rw [eq]
  simp only [arrival, twice_masked, rows]

theorem first_column_fixed (s : Finset α) (table : α → Board) (d : Board) (r c : Counts)
    (hr : ∀ a ∈ s, rows (table a) = r)
    (hc : ∀ a ∈ s, columns (table a) d = c)
    (hi : Set.InjOn table (s : Set α)) (fixed : c.1 = 0 ∨ c.1 = 3) :
    s.card ≤ 3 := by
  refine three_patterns s (fun a => transpose (arrival (table a) d))
    (transpose d) c r hc ?_ ?_ fixed
  · intro a ha
    rw [undo, hr a ha]
  · intro a ha b hb he
    have hu : ∀ v : Board, arrival (transpose (transpose (arrival v d))) d = v := by
      intro v
      change arrival (arrival v d) d = v
      simp only [arrival, twice_masked]
    apply hi ha hb
    exact (hu (table a)).symm.trans
      ((congrArg (fun x => arrival (transpose x) d) he).trans (hu (table b)))

def e₁ : Bits := (true, false, false)
def e₂ : Bits := (false, true, false)
def e₃ : Bits := (false, false, true)
def noMask : Board :=
  ((false,false,false), (false,false,false), (false,false,false))

/-- Las seis matrices de permutación. -/
theorem six_attained : ∃ s : Finset Board, s.card = 6 ∧
    ∀ x ∈ s, rows x = (1,1,1) ∧ columns x noMask = (1,1,1) := by
  refine ⟨{(e₁,e₂,e₃), (e₁,e₃,e₂), (e₂,e₁,e₃), (e₂,e₃,e₁),
    (e₃,e₁,e₂), (e₃,e₂,e₁)}, ?_⟩
  decide +kernel

/-- La columna inicial es constante y la segunda determina la tercera. -/
theorem three_attained : ∃ s : Finset Board, s.card = 3 ∧
    ∀ x ∈ s, rows x = (1,1,1) ∧ columns x noMask = (0,1,2) := by
  refine ⟨{(e₂,e₃,e₃), (e₃,e₂,e₃), (e₃,e₃,e₂)}, ?_⟩
  decide +kernel

end Multiplicidad.CuotasFirmadas
