/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AreaBola

/-!
# Cuatro veces g puntos en cada sección de la banda

Fijado un cuarto de arista, se elige un ciclo que empieza por esa
arista orientada. Desde el vértice de partida se marcan 2g+1 octavos
impares en el sentido del ciclo y 2g−1 en el contrario. La distancia
máxima al cuarto se acota usando el otro extremo de la arista para las
posiciones posteriores. La suma de los dos alcances opuestos es menor
que una vuelta aun si el ciclo tiene exactamente g aristas. Se requiere
g ≥ 3 y ausencia de puentes.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Estimación de cada sección de la banda en la misma retícula empleada para las bolas.

## Main results

* `band_span`: Residuo y alcance según el sentido.
* `band_points`: Inyección de 4g posiciones en cada sección de la banda.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph
open scoped ENat

variable {g : Nat}

def turnBack (i : Fin (4*g)) : Bool := decide (2*g < i.val)

def extent (i : Fin (4*g)) : Nat :=
  if 2*g < i.val then 2*(i.val-(2*g+1))+1 else 2*i.val+1

theorem band_span (i : Fin (4*g)) : extent i % 2 = 1 ∧ extent i ≤ 4*g+1 ∧
    (turnBack i = true → extent i+3 ≤ 4*g) := by
  simp only [turnBack,decide_eq_true_eq,extent]
  split <;> omega

theorem band_index {i j : Fin (4*g)} (t : turnBack i = turnBack j)
    (e : extent i = extent j) : i = j := by
  apply Fin.ext
  unfold turnBack at t
  unfold extent at e
  split_ifs at e <;> simp_all
  omega

variable {V : Type} [DecidableEq V] {H : SimpleGraph V}

theorem band_points (h3 : 3 ≤ g) (freeEdges : Bridgeless H)
    (hg : (g : ℕ∞) ≤ H.egirth) (d : H.Dart) :
    ∃ f : Fin (4*g) → Eighth H, Function.Injective f ∧ ∀ i, Band g (d,f i) := by
  obtain ⟨p,hp,len,head⟩ := cycle_at_dart freeEdges hg d
  have pick (i : Fin (4*g)) : ∃ e : Eighth H,
      OnArc (ray p (turnBack i)) (extent i) e.1 (offset e.2) := by
    obtain ⟨odd,bound,_⟩ := band_span i
    exact find_eighth _ (by rw [ray_length]; omega) odd
  choose f hf using pick
  refine ⟨f,?_,?_⟩
  · intro i j eq
    have a := hf i
    have b := hf j
    rw [eq] at a
    by_cases same : turnBack i = turnBack j
    · rw [same] at a
      have tr : (ray p (turnBack j)).IsTrail := by
        cases turnBack j
        · exact hp.isCircuit.isTrail
        · exact hp.reverse.isCircuit.isTrail
      exact band_index same (OnArc.unique tr a b)
    · have small : extent i + extent j < 8*p.length := by
        obtain ⟨_,u,r⟩ := band_span i
        obtain ⟨_,v,s⟩ := band_span j
        cases hi : turnBack i <;> cases hj : turnBack j <;> simp [hi,hj] at same r s <;> omega
      exact False.elim (same (ray_unique hp.isCircuit.isTrail
        (offset_pos (f j).2).2.le small a b).1)
  · intro i
    have a := hf i
    obtain ⟨l,r⟩ := offset_pos (f i).2
    obtain ⟨_,u,s⟩ := band_span i
    by_cases low : extent i+2 < 4*g
    · have old : Near d.fst d 2 2 := Or.inl ⟨0,Reach.refl H _,le_rfl⟩
      exact ⟨d.fst,2,extent i,old,a.from_start l r,by omega⟩
    · have dir : turnBack i = false := by cases h : turnBack i <;> simp [h] at s ⊢; omega
      rw [dir] at a
      change OnArc p (extent i) (f i).1 (offset (f i).2) at a
      have fromNext := a.near l r (i := 1) (by omega)
      rw [head] at fromNext
      have old : Near d.snd d 2 6 := Or.inr ⟨0,Reach.refl H _,le_rfl⟩
      exact ⟨d.snd,6,extent i-8,old,fromNext,by omega⟩

end Multiplicidad.Tramos
