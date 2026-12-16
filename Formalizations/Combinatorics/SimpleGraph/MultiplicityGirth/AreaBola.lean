/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RayosArista

/-!
# Recuento exacto de cuatro triángulos por bola

Para K = (g−2ℓ)₊ cada par de sentidos aporta al menos K² puntos.
Se toma un cuadrado de índices de lado K y se recorre el borde de cada
subcuadrado de lado j+1 para obtener los 2j+1 puntos de una sección.
Las coordenadas primera y segunda tienen residuos 2 módulo 4 e impar
respectivamente. Ningún punto cae en la frontera de la bola abierta.
Los dos ciclos incidentes pueden coincidir. La estimación requiere que
el grafo H no tenga puentes y tenga cintura al menos g.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cuatro veces K² puntos distintos por orientación, a razón de ocho puntos por unidad de área del producto.

## Main results

* `square_bounds`: Posiciones admisibles en los dos retículos.
* `square_unique`: Recuperación del par de índices.
* `ball_points`: Inyección de cuatro cuadrados de lado K en una bola.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph
open scoped ENat

abbrev Square (K : Nat) := Fin K × Fin K
abbrev Quad (K : Nat) := (Bool × Bool) × Square K

variable {K : Nat}

def horizontal (a : Square K) :=
  4*(K-1-max a.1.val a.2.val)+2

def vertical (a : Square K) :=
  if a.1.val ≤ a.2.val then 2*a.1.val+1 else 2*(a.1.val+a.2.val+1)+1

theorem square_bounds (a : Square K) : horizontal a % 4 = 2 ∧ vertical a % 2 = 1 ∧
    horizontal a + vertical a < 4*K := by
  unfold horizontal vertical
  split <;> omega

theorem square_unique {a b : Square K} (h : horizontal a = horizontal b)
    (v : vertical a = vertical b) : a = b := by
  unfold horizontal at h
  unfold vertical at v
  apply Prod.ext <;> apply Fin.ext <;> split_ifs at v <;> omega

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {g : Nat}

theorem offset_pos (i : Bool) : 0 < offset i ∧ offset i < 8 := by
  cases i <;> decide

theorem ball_points (freeEdges : Bridgeless H) (hg : (g : ℕ∞) ≤ H.egirth)
    (R : Strip G H) (i : Bool) :
    ∃ f : Quad (g-2*R.body.card) → Cell H, Function.Injective f ∧ ∀ a, Ball R i g (f a) := by
  obtain ⟨p,hp,len⟩ := cycle_at_vertex freeEdges hg (R.marked i)
  obtain ⟨q,hq,len'⟩ := cycle_at_vertex freeEdges hg (R.marked (!i))
  let k := g-2*R.body.card
  have pick (a : Quad k) : ∃ z : Cell H,
      OnArc (ray p a.1.1) (horizontal a.2) z.1 2 ∧
      OnArc (ray q a.1.2) (vertical a.2) z.2.1 (offset z.2.2) := by
    obtain ⟨res1,res2,short⟩ := square_bounds a.2
    obtain ⟨x,hx⟩ := find_quarter (ray p a.1.1) (by rw [ray_length]; omega) res1
    obtain ⟨y,hy⟩ := find_eighth (ray q a.1.2) (by rw [ray_length]; omega) res2
    exact ⟨(x,y),hx,hy⟩
  choose f hf using pick
  refine ⟨f,?_,?_⟩
  · intro a b eq
    obtain ⟨ha,va⟩ := hf a
    obtain ⟨hb,vb⟩ := hf b
    rw [eq] at ha va
    have sa := (square_bounds a.2).2.2
    have sb := (square_bounds b.2).2.2
    obtain ⟨i1,h⟩ := ray_unique hp.isCircuit.isTrail (by decide : 2 ≤ 8) (by omega) ha hb
    obtain ⟨i2,v⟩ := ray_unique hq.isCircuit.isTrail
      (offset_pos (f b).2.2).2.le (by omega) va vb
    exact Prod.ext (Prod.ext i1 i2) (square_unique h v)
  · intro a
    obtain ⟨ha,va⟩ := hf a
    obtain ⟨l,r⟩ := offset_pos (f a).2.2
    have s := (square_bounds a.2).2.2
    exact ⟨_,_,ha.from_start (by decide) (by decide),va.from_start l r,by omega⟩

end Multiplicidad.Tramos
