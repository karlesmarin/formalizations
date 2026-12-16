/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SeparacionTramos

/-!
# Bolas disjuntas en dos retículas de arista

La primera coordenada toma los puntos situados a un cuarto de arista
desde cada extremo. La segunda toma los octavos primero y tercero desde
cada extremo. Los costes se miden en octavos. Dos certificados que llegan
al mismo punto se unen por su extremo común o mediante la arista entera.
Las dos orientaciones de cada tramo dan bolsas de puntos disjuntas entre
sí, disjuntas entre tramos sin aristas comunes y ajenas a la banda de
distancia menor que g/2 certificada por un vértice intermedio.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Disjunción del empaquetamiento discreto. Las estimaciones de cardinal de bolas y banda se prueban aparte.

## Main results

* `Near.meet`: Conexión entre orígenes mediante un punto interior compartido.
* `ball_excludes_band`: Incompatibilidad de un punto de bola con la banda.
* `ball_direction`: Las dos orientaciones de un tramo se separan.
* `ball_separation`: Dos tramos disjuntos producen bolas disjuntas.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph
open scoped ENat

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {x y : V}
variable {g a b r : Nat} {d : H.Dart}

/-- La posición se mide desde el inicio de la arista orientada. -/
def Near (x : V) (d : H.Dart) (r n : Nat) : Prop :=
  (∃ h, Reach H x d.fst h ∧ h+r ≤ n) ∨
  (∃ h, Reach H x d.snd h ∧ h+(8-r) ≤ n)

theorem Near.meet (p : Near x d r a) (q : Near y d r b) : Reach H x y (a+b) := by
  rcases p with ⟨_,p,hp⟩|⟨_,p,hp⟩ <;> rcases q with ⟨_,q,hq⟩|⟨_,q,hq⟩
  · exact (p.trans q.symm).grow (by omega)
  · exact ((p.trans (Reach.edge d.adj)).trans q.symm).grow (by omega)
  · exact ((p.trans (Reach.edge d.adj.symm)).trans q.symm).grow (by omega)
  · exact (p.trans q.symm).grow (by omega)

abbrev Eighth (H : SimpleGraph V) := H.Dart × Bool
abbrev Cell (H : SimpleGraph V) := H.Dart × Eighth H

def offset (i : Bool) : Nat := if i then 3 else 1

def Window (x y : V) (z : Cell H) (length limit : Nat) : Prop :=
  ∃ a b, Near x z.1 2 a ∧ Near y z.2.1 (offset z.2.2) b ∧ length+a+b < limit

def Band (g : Nat) (z : Cell H) : Prop := ∃ x, Window x x z 0 (4*g)

def Ball (R : Strip G H) (i : Bool) (g : Nat) (z : Cell H) : Prop :=
  Window (R.tip i) (R.tip (!i)) z (8*R.body.card) (4*g)

variable [Fintype V] {R S : Strip G H} {i j : Bool} {z : Cell H}

theorem ball_excludes_band (sub : H ≤ G) (hg : (g : ℕ∞) ≤ G.egirth)
    (ball : Ball R i g z) (band : Band g z) : False := by
  obtain ⟨_,_,p,q,h⟩ := ball
  obtain ⟨_,_,_,p',q',h'⟩ := band
  have := R.one i sub hg ((p.meet p').trans (q'.meet q))
  omega

theorem ball_direction (sub : H ≤ G) (hg : (g : ℕ∞) ≤ G.egirth)
    (p : Ball R i g z) (q : Ball R j g z) : i = j := by
  by_contra ne
  have opp : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  obtain ⟨_,_,a,_,h⟩ := p
  obtain ⟨_,_,b,_,h'⟩ := q
  have := R.one i sub hg (a.meet b)
  omega

theorem ball_separation (sub : H ≤ G) (hg : (g : ℕ∞) ≤ G.egirth)
    (dis : Disjoint R.body S.body) (p : Ball R i g z) (q : Ball S j g z) : False := by
  obtain ⟨_,_,a,b,h⟩ := p
  obtain ⟨_,_,a',b',h'⟩ := q
  have := R.two S i j dis sub hg (a.meet a') (b.meet b')
  omega

end Multiplicidad.Tramos
