/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AreaProducto

/-!
# Discos discretos para enlaces de longitud también nula

Para un grafo de puertos sin puentes y de cintura al menos g,
cada enlace tiene longitud natural y dos extremos. Se exigen las
dos desigualdades de separación del artículo en octavos de arista.
No se exige un cuerpo de aristas no vacío para cada enlace. Se
reutilizan las celdas y las posiciones en aristas de AreaBola y la
banda de BolasOctavos. Las desigualdades de separación para los
puertos formales aún son hipótesis en este archivo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Extensión de la parte de discos del modelo discreto a longitudes cero.

## Main results

* `Tested.outside`: Ningún disco alcanza la banda.
* `Tested.apart`: Los discos de enlaces distintos son disjuntos.
* `Tested.points`: Se inyecta en cada disco el número exacto de celdas de la cuadrícula.
-/

@[expose] public section

namespace Multiplicidad.Puertos

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical

variable {V I : Type} [DecidableEq V] {H : SimpleGraph V} {g : Nat}

structure Tested (H : SimpleGraph V) (I : Type) (g : Nat) where
  len : I → Nat
  tip : I → Bool → V
  live : ∀ a i, tip a i ∈ H.support
  one : ∀ a i {d}, Reach H (tip a i) (tip a (!i)) d → 8*g ≤ 8*len a + d
  two : ∀ a b, a ≠ b → ∀ i j {d f}, Reach H (tip a i) (tip b j) d →
    Reach H (tip a (!i)) (tip b (!j)) f → 8*g ≤ 8*len a + 8*len b + d + f

variable (T : Tested H I g) {a b : I} {i j : Bool} {z : Cell H}

def Tested.disc (a : I) (i : Bool) (z : Cell H) : Prop :=
  Window (T.tip a i) (T.tip a (!i)) z (8*T.len a) (4*g)

theorem Tested.outside (ball : T.disc a i z) (band : Band g z) : False := by
  obtain ⟨_,_,p,q,h⟩ := ball
  obtain ⟨_,_,_,p',q',h'⟩ := band
  have := T.one a i ((p.meet p').trans (q'.meet q))
  omega

theorem Tested.direction (p : T.disc a i z) (q : T.disc a j z) : i = j := by
  by_contra ne
  have opp : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  obtain ⟨_,_,u,_,h⟩ := p
  obtain ⟨_,_,v,_,h'⟩ := q
  have := T.one a i (u.meet v)
  omega

theorem Tested.apart (ne : a ≠ b) (p : T.disc a i z) (q : T.disc b j z) : False := by
  obtain ⟨_,_,u,v,h⟩ := p
  obtain ⟨_,_,u',v',h'⟩ := q
  have := T.two a b ne i j (u.meet u') (v.meet v')
  omega

theorem Tested.points (freeEdges : Bridgeless H) (hg : (g : ℕ∞) ≤ H.egirth)
    (t : I) (i : Bool) :
    ∃ f : Quad (g-2*T.len t) → Cell H, Function.Injective f ∧ ∀ a, T.disc t i (f a) := by
  obtain ⟨p,hp,len⟩ := cycle_at_vertex freeEdges hg (T.live t i)
  obtain ⟨q,hq,len'⟩ := cycle_at_vertex freeEdges hg (T.live t (!i))
  let k := g-2*T.len t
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

end Multiplicidad.Puertos
