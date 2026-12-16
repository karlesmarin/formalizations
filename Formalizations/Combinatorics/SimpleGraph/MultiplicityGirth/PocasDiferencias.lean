/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.OrdenPareja

/-!
# Del recuento en un círculo a la cota inferior de orden

Para h≤r<g, h=⌈g/2⌉, las cotas sobre el exceso x obtenidas
al contar dos puertos vecinos y al considerar la paridad de h bastan
para la cota inferior de orden de la pareja. Se incluye el redondeo
de las medias unidades cuando g es impar. Aquí el recuento de puertos
y la obstrucción hamiltoniana al caso recto son hipótesis.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Deducción aritmética para r<g, incluidas las dos elecciones de p.

## Main results

* `toll_spec`: Equivalencia del peaje entero con la desigualdad lineal de dos enlaces.
* `charge_bound`: Deducción de la cota cuando r excede h.
* `few_differences`: Deducción de la cota para todo h≤r<g.
-/

@[expose] public section

namespace Multiplicidad.Pareja

def toll (g r : Nat) : Nat := r+g%2-half g-1

variable {g r n p x h j o : Nat}

theorem toll_spec (hg : 3 ≤ g) (y : Nat) :
    toll g r ≤ y ↔ 2*r ≤ g + 2 + 2*y := by
  obtain ⟨_,_,_⟩ := params hg
  unfold toll
  omega

theorem total_linear (hp : p ≤ r) (hr : r ≤ g) :
    r+p+(r-p)*(g-r)+x + (p*g + r*r) = r+p+r*g+p*r+x := by
  have a := Nat.sub_add_cancel hp
  have b := Nat.sub_add_cancel hr
  linarith only [congrArg (fun z => z*(g-r)) a,congrArg (fun z => r*z) b,
    congrArg (fun z => p*z) b]

theorem same_radius (hg : 3 ≤ g) (hp : p ≤ 1) (hr : r = half g)
    (low : r+p+(r-p)*(g-r)+x ≤ n)
    (expensive : 4 ≤ r → r%2 = 0 → r/2 ≤ x) : value g p ≤ n := by
  obtain ⟨a,b,c⟩ := params hg
  subst r
  have t := total_linear (x := x) (show p ≤ half g by omega) (show half g ≤ g by omega)
  have f := value_add hg hp c b
  have d : correction (half g) * (if g%2 = 0 then p else half g/2) ≤ x := by
    unfold correction
    split
    · simp only [one_mul]
      split <;> omega
    · simp
  linarith only [low,t,d,f,congrArg (fun z => z*half g) b,congrArg (fun z => z*p) b]

theorem lift_bonus (ho : o ≤ 1) (hj : 1 ≤ j) (lt : j < h) (p : Nat) :
    2*(correction h * (if o = 0 then p else h/2)) ≤
      (j+o-1)*(h-j)+2*p*(1-o)+1 := by
  have b : correction h ≤ 1 := by unfold correction; split <;> decide
  rcases show o=0 ∨ o=1 by omega with rfl|rfl
  · have c := Nat.mul_le_mul_right p b
    simp only [↓reduceIte,Nat.sub_zero,mul_one]
    omega
  · have c := Nat.mul_le_mul_right (h/2) b
    have d := Nat.sub_add_cancel (show j ≤ h by omega)
    have t : h-1 ≤ j*(h-j) := by
      have u : 1 ≤ h-j := by omega
      have v : j + (h-j) ≤ j*(h-j)+1 := by nlinarith
      omega
    simp
    omega

theorem charge_bound (hg : 3 ≤ g) (hp : p ≤ 1) (hr : half g < r) (rg : r < g)
    (low : r+p+(r-p)*(g-r)+x ≤ n)
    (charge : (r-2*p)*toll g r ≤ 2*x) : value g p ≤ n := by
  obtain ⟨a,b,c⟩ := params hg
  have t := total_linear (x := x) (show p ≤ r by omega) (show r ≤ g by omega)
  have f := value_add hg hp c b
  let j := r-half g
  have jl : 1 ≤ j := by unfold j; omega
  have ju : j < half g := by unfold j; omega
  have d := lift_bonus c jl ju p
  have nj : r = half g+j := by unfold j; omega
  have tc : toll g r = j+g%2-1 := by unfold toll j; omega
  rw [← tc] at d
  have h₁ : toll g r + 1 = j+g%2 := by omega
  have h₂ : half g-j+j = half g := Nat.sub_add_cancel (by omega)
  have h₃ : 1-g%2 + g%2 = 1 := Nat.sub_add_cancel c
  have h₄ : r-2*p + 2*p = r := Nat.sub_add_cancel (by omega)
  generalize toll g r = z at charge d h₁
  have e : 2*value g p ≤ 2*n+1 := by
    rw [nj] at t low charge h₄
    linarith only [t,low,charge,d,f,b,h₁,
      congrArg (fun z => z*half g) b,congrArg (fun z => z*p) b,
      congrArg (fun z => z*j) b,congrArg (fun u => u*z) h₂,
      congrArg (fun z => z*p) h₃,congrArg (fun u => u*z) h₄,
      congrArg (fun z => z*half g) h₁,congrArg (fun z => z*j) h₁,
      congrArg (fun z => z*p) h₁]
  omega

theorem few_differences (hg : 3 ≤ g) (hp : p ≤ 1) (hr : half g ≤ r) (rg : r < g)
    (low : r+p+(r-p)*(g-r)+x ≤ n)
    (charge : (r-2*p)*toll g r ≤ 2*x)
    (parity : r = half g → 4 ≤ r → r%2 = 0 → r/2 ≤ x) : value g p ≤ n := by
  rcases hr.eq_or_lt with h|h
  · exact same_radius hg hp h.symm low (parity h.symm)
  exact charge_bound hg hp h rg low charge

end Multiplicidad.Pareja
