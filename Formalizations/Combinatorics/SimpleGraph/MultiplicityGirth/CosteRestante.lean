/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SuprimirEtiquetas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RealizarLongitud
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorteSistole

/-!
# Conservación de la distancia y coste de las aristas restantes

Se extiende por ceros cada palabra del grafo residual. Se mantiene la cota de distancia sin modificar su peso. Si anular K fuerza la anulación de las aristas borradas y b≥a+|K|, el grafo residual tiene rango al menos a. Para toda distancia d≥3, su masa es al menos A d cuando a es positivo y A≤c_a.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta traducción de las estimaciones del lema 2.4 de Kennard, Wiemeler y Wilking a pesos enteros permite pesos nulos y varias componentes. La condición d≥3 procede de la recuperación de un grafo simple.

## Main results

* `pad_valid`: La extensión por ceros satisface las ecuaciones iniciales
* `pad_weight`: Se conserva el peso de cada palabra restante
* `remaining_distance`: La eliminación de aristas no disminuye la distancia
* `mass_left`: Cota del coste residual a través de rango y coordenadas independientes
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos Multiplicidad.Sistole
open scoped Classical
noncomputable section

variable {V E : Type}

def pad (R : Finset E) (x : Keep R → ZMod 2) (e : E) : ZMod 2 :=
  if h : e ∈ R then 0 else x ⟨e,h⟩

theorem keep_pad (R : Finset E) (x : Keep R → ZMod 2) : keep R (pad R x) = x := by
  funext i
  simp [keep,pad,i.property]

variable [Fintype E] {G : Multi V E} {K R : Finset E}
variable {w : E → Nat} {b d m : Nat}

theorem pad_valid {x : Keep R → ZMod 2} (hx : Valid (remains G R) x) :
    Valid G (pad R x) := by
  intro f
  have zero : (∑ i ∈ R, pad R x i * col G f i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [pad,hi])
  rw [test,← sum_keep R,zero,zero_add]
  have hi := hx f
  rw [← keep_pad R x] at hi
  exact hi

theorem pad_weight (R : Finset E) (w : E → Nat) (x : Keep R → ZMod 2) :
    weight w (pad R x) = weight (keep R w) x := by
  have zero : (∑ i ∈ R, if pad R x i ≠ 0 then w i else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [pad,hi])
  rw [weight_sum,← sum_keep R,zero,zero_add,weight_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [pad,i.property,keep]

theorem remaining_distance (h : Distance G d w) (R : Finset E) :
    Distance (remains G R) d (keep R w) := by
  intro x hx ne
  have nz : pad R x ≠ 0 := by
    intro eq
    apply ne
    rw [← keep_pad R x,eq]
    rfl
  rw [← pad_weight]
  exact h _ (pad_valid hx) nz

variable [Fintype V] {a A : Nat}

theorem mass_left (state : Realizes G b d m w) (hd : 3 ≤ d) (h : Forces G K R)
    (room : K.card + a ≤ b) (ha : 0 < a) (hc : (A : ℝ) ≤ c a) :
    (∑ i ∈ R, w i) + A*d ≤ m := by
  have loss := rank_remains h
  rw [realized_rank state.1] at loss
  have r : a ≤ rank (remains G R) := by omega
  have rest : Realizes (remains G R) (rank (remains G R)) d (cost (keep R w)) (keep R w) :=
    ⟨word_count _,remaining_distance state.2.1 R,rfl⟩
  have bound := size_lower (ha.trans_le r) (integer_length hd rest)
  have low := (mul_le_mul_of_nonneg_right (hc.trans (c_mono ha r))
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans bound
  have fit : A*d ≤ cost (keep R w) := by exact_mod_cast low
  have eq : (∑ i ∈ R, w i) + cost (keep R w) = m := (sum_keep R w).trans state.2.2
  omega

end

end Multiplicidad.KWW
