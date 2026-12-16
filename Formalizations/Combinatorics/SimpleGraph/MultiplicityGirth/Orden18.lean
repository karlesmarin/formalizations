/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Init

/-!
# Orden para dieciocho caminos y distancias en el círculo de dos semicírculos

Se toma el menor d congruente con 2 módulo 6 que satisface 4d ≥ g. Se cuentan
los cuatro polos, los seis brazos, once cadenas largas y seis familias de
cadenas cortas después de retirar una cadena larga común. Se dan cotas
explícitas de error para todo g ≥ 3. La proyección identifica los extremos
de cada conector. Sobre un recorrido cuyos pasos se proyectan a distancia
a lo sumo uno, los extremos de una conexión corta distan al menos s − 3.
La clasificación de los ciclos y el hecho de que los recorridos se proyecten
como se indica son condiciones de aplicación de estas desigualdades.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Cálculo aritmético y métrico de la cota superior en thm:eighteen. Todas las desigualdades se formulan sin redondeos implícitos.

## Main results

* `least`: Minimalidad y margen de redondeo de d.
* `order_bounds`: Entre 3g²/4 y 3g²/4 + 43g vértices para todo g ≥ 3.
* `opposite`: Distancia proyectada para un enlace corto en cualquiera de los dos sentidos.
* `one_short`: Cota para el recorrido que se cierra con una única cadena corta.
-/

@[expose] public section

namespace Multiplicidad.Orden

def blocks (g : Nat) := 2 + 6 * ((g+15)/24)
def halfUp (g : Nat) := (g+1)/2
def armLen (g : Nat) := 2 * blocks g + 1
def linkLen (g : Nat) := halfUp g + 3

def vertices (g : Nat) : Nat :=
  4 + 12 * blocks g + 11 * (g-1) + 6 * (blocks g-2) * (halfUp g+2)

theorem least (g : Nat) :
    2 ≤ blocks g ∧ blocks g % 6 = 2 ∧ g ≤ 4 * blocks g ∧ 4 * blocks g ≤ g+23 ∧
    ∀ d : Nat, d % 6 = 2 → g ≤ 4*d → blocks g ≤ d := by
  unfold blocks
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro d hd hg
  omega

theorem order_bounds {g : Nat} (hg : 3 ≤ g) :
    3*g*g ≤ 4*vertices g ∧ 4*vertices g ≤ 3*g*g + 172*g := by
  obtain ⟨hb, _, lo, hi, _⟩ := least g
  have h₁ : g ≤ 2*halfUp g := by unfold halfUp; omega
  have h₂ : 2*halfUp g ≤ g+1 := by unfold halfUp; omega
  have dl : g ≤ 4*(blocks g-2)+8 := by omega
  have du : 4*(blocks g-2) ≤ g+15 := by omega
  have lower := Nat.mul_le_mul dl h₁
  have upper := Nat.mul_le_mul du h₂
  unfold vertices
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_left_comm (blocks g-2) 2] at lower upper ⊢
  constructor
  · omega
  · by_cases big : 9 ≤ g
    · omega
    · have hsmall : blocks g-2 = 0 := by unfold blocks; omega
      rw [hsmall]
      have positive := Nat.zero_le (g*g)
      have gg := Nat.mul_le_mul_left g (show 3 ≤ g from hg)
      omega

/-- Distancia entre representantes del intervalo cerrado [0,2s]. -/
def linear (x y : Nat) := x-y + (y-x)
def circular (s x y : Nat) := min (linear x y) (2*s - linear x y)

theorem triangle {s x y z : Nat} (hx : x ≤ 2*s) (hy : y ≤ 2*s) (hz : z ≤ 2*s) :
    circular s x z ≤ circular s x y + circular s y z := by
  unfold circular linear
  omega

def point (s : Nat) (arm : Bool) (x : Nat) := if arm then s+x else x

theorem opposite {s j : Nat} (hs : 2*j+5 < s) (i : Bool) :
    circular s (point s i (2*j+2)) (point s (!i) (2*j+5)) = s-3 := by
  cases i <;> simp [circular, linear, point] <;> omega

/-- Recorrido proyectado. Los pasos de longitud cero incluyen los conectores. -/
inductive Projected (s : Nat) : Nat → Nat → Nat → Prop
  | stay {x : Nat} : x ≤ 2*s → Projected s x x 0
  | move {x y z n : Nat} : x ≤ 2*s → circular s x y ≤ 1 →
      Projected s y z n → Projected s x z (n+1)

theorem shortens {s x y n : Nat} (h : Projected s x y n) :
    x ≤ 2*s ∧ y ≤ 2*s ∧ circular s x y ≤ n := by
  induction h with
  | stay hx => exact ⟨hx, hx, by simp [circular, linear]⟩
  | move hx hstep _ ih => exact ⟨hx, ih.2.1, by
      have := triangle hx ih.1 ih.2.1
      omega⟩

theorem one_short {g j n : Nat} (hj : j+2 < blocks g) (i : Bool)
    (h : Projected (armLen g) (point (armLen g) i (2*j+2))
      (point (armLen g) (!i) (2*j+5)) n) :
    g ≤ linkLen g + n := by
  have far := (shortens h).2.2
  rw [opposite (by unfold armLen; omega) i] at far
  have lo := (least g).2.2.1
  unfold armLen at far
  unfold linkLen halfUp
  omega

theorem two_links (g : Nat) : g ≤ 2 * linkLen g := by
  unfold linkLen halfUp
  omega

theorem two_arms (g : Nat) : g ≤ 2 * armLen g := by
  have := (least g).2.2.1
  unfold armLen
  omega

end Multiplicidad.Orden
