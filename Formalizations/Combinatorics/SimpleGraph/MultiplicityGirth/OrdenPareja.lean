/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Tactic.Linarith

/-!
# Orden propuesto para dos caminos o dos ciclos

Para g≥3 se escribe g=2h−o con o=0 o 1 y se toma p=0 para
ciclos y p=1 para caminos. Se prueban las cuatro expresiones del
orden del teorema principal y su coincidencia con el recuento formal
de puertos y longitudes de la construcción. En este archivo no se
presupone un grafo ni se demuestra aún que el orden sea realizable
o mínimo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Aritmética de la construcción y casos de paridad de la primera sección de la prueba.

## Main results

* `even_value`: Expresa el valor para g=2h.
* `odd_value`: Expresa el valor para g=2h−1.
* `construction_order`: El recuento de la construcción coincide con el objetivo.
-/

@[expose] public section

namespace Multiplicidad.Pareja

def half (g : Nat) : Nat := (g+1)/2

def correction (h : Nat) : Nat := if 4 ≤ h ∧ h%2 = 0 then 1 else 0

def bonus (g p : Nat) : Nat :=
  correction (half g) * (if g%2 = 0 then p else half g/2)

def value (g p : Nat) : Nat :=
  let h := half g
  h*h + h + p*(1+g%2) + bonus g p - (p + g%2)*h

def pairs (g : Nat) : Nat := half g + correction (half g)

def extra (g p : Nat) : Nat :=
  if g%2 = 1 ∧ correction (half g) = 1 then half g/2 + 1 - p else 0

variable {g p h r o : Nat}

theorem params (hg : 3 ≤ g) : 2 ≤ half g ∧ g+g%2 = 2*half g ∧ g%2 ≤ 1 := by
  unfold half
  omega

theorem flags (hg : 3 ≤ g) (ho : o ≤ 1) (hd : g+o = 2*h) :
    2 ≤ h ∧ half g = h ∧ g%2 = o := by
  unfold half
  omega

theorem pairs_spec (hg : 3 ≤ g) :
    2 ≤ pairs g ∧ pairs g < g ∧ g ≤ 2*pairs g ∧ (pairs g = 2 ∨ pairs g % 2 = 1) := by
  obtain ⟨_,_,_⟩ := params hg
  unfold pairs correction
  split <;> omega

theorem value_add (hg : 3 ≤ g) (hp : p ≤ 1) (ho : o ≤ 1) (hd : g+o = 2*h) :
    value g p + (p+o)*h = h*h + h + p*(1+o) + correction h * (if o = 0 then p else h/2) := by
  obtain ⟨a,b,c⟩ := flags hg ho hd
  unfold value bonus
  rw [b,c]
  apply Nat.sub_add_cancel
  have t : p+o ≤ h := by omega
  exact le_trans (Nat.mul_le_mul_right h t) (by omega)

theorem even_value (hh : 2 ≤ h) :
    value (2*h) 0 = h*(h+1) ∧ value (2*h) 1 = h*h+1+correction h := by
  have a := value_add (g := 2*h) (h := h) (o := 0) (p := 0) (by omega) (by decide)
    (by decide) (by omega)
  have b := value_add (g := 2*h) (h := h) (o := 0) (p := 1) (by omega) (by decide)
    (by decide) (by omega)
  simp only [↓reduceIte] at a b
  constructor <;> nlinarith

theorem odd_value (hh : 2 ≤ h) :
    value (2*h-1) 0 = h*h+correction h*(h/2) ∧
    value (2*h-1) 1 = h*h-h+2+correction h*(h/2) := by
  have a := value_add (g := 2*h-1) (h := h) (o := 1) (p := 0) (by omega) (by decide)
    (by decide) (by omega)
  have b := value_add (g := 2*h-1) (h := h) (o := 1) (p := 1) (by omega) (by decide)
    (by decide) (by omega)
  have d := Nat.sub_add_cancel (show h ≤ h*h by nlinarith)
  simp only [Nat.one_ne_zero, ↓reduceIte] at a b
  constructor <;> nlinarith

theorem construction_order (hg : 3 ≤ g) (hp : p ≤ 1) (hr : r = pairs g) :
    r+p+(r-p)*(g-r)+extra g p = value g p := by
  obtain ⟨a,b,c⟩ := params hg
  have hr' := pairs_spec hg
  have u := Nat.sub_add_cancel (show p ≤ r by omega)
  have v := Nat.sub_add_cancel (show r ≤ g by omega)
  have w : (r-p)*(g-r)+p*g+r*r = r*g+p*r := by
    linarith only [congrArg (fun z => z*(g-r)) u,congrArg (fun z => r*z) v,
      congrArg (fun z => p*z) v]
  have z := value_add hg hp c b
  unfold pairs at hr
  unfold extra
  by_cases k : 4 ≤ half g ∧ half g%2 = 0
  · have eq : correction (half g) = 1 := by simp [correction,k]
    rw [eq] at hr z ⊢
    have d := Nat.sub_add_cancel (show p ≤ half g/2+1 by omega)
    rcases show g%2 = 0 ∨ g%2 = 1 by omega with q|q
    · simp [q] at b z ⊢
      rw [hr] at w ⊢
      linarith only [w,z,b,congrArg (fun z => z * half g) b,congrArg (fun z => z*p) b]
    · simp [q] at b z ⊢
      rw [hr] at w ⊢
      linarith only [w,z,b,d,congrArg (fun z => z * half g) b,congrArg (fun z => z*p) b]
  · have eq : correction (half g) = 0 := by simp [correction,k]
    simp [eq] at hr z ⊢
    rw [hr] at w ⊢
    linarith only [w,z,b,congrArg (fun z => z * half g) b,congrArg (fun z => z*p) b]

end Multiplicidad.Pareja
