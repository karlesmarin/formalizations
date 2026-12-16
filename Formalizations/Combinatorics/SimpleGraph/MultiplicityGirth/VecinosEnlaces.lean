/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PosicionesEnlaces
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PocasDiferencias

/-!
# Exceso exigido por dos extremos consecutivos

Con 3≤g y r<g, las antípodas de dos posiciones consecutivas son consecutivas. Se obtiene un recorrido entre extremos de retorno a partir de sus excesos y se aplica la separación de dos enlaces. Si ambos extremos consecutivos son del mismo enlace se emplea su separación individual.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. El recorrido se acota en octavos de arista, sin suponer disjuntos los arcos del círculo.

## Main results

* `Circle.mates`: Recorrido corto entre los extremos opuestos
* `Circle.neighboring`: Suma mínima de excesos para una pareja de extremos consecutivos
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V} {p g : Nat}
variable {D : Duo G p} (C : Circle D) (T : Links D I)

theorem Circle.to_anti (gir : (g : ℕ∞) ≤ G.egirth) (lo : D.r < g) (i : I) (b : Bool) :
    Reach D.H (C.atPos (antipode D.r (C.place T i b))) ((T.R i).tip (!b))
      (8*T.slack g i) := by
  have t := C.around (anti_bound (C.place_lt T i b)) (C.place_lt T i (!b))
  rw [C.site T i (!b)] at t
  exact t.grow (Nat.mul_le_mul_left 8 (C.near_anti T gir lo i b))

theorem Circle.mates (gir : (g : ℕ∞) ≤ G.egirth) (lo : D.r < g) (i j : I) (b c : Bool)
    (adj : succAt D.r (C.place T i b) = C.place T j c) :
    Reach D.H ((T.R i).tip (!b)) ((T.R j).tip (!c)) (8*(T.slack g i+1+T.slack g j)) := by
  have t := C.next (anti_bound (C.place_lt T i b))
  rw [← anti_succ (C.place_lt T i b),adj] at t
  have d := ((C.to_anti T gir lo i b).symm.trans (Reach.edge t)).trans (C.to_anti T gir lo j c)
  exact d.grow (by omega)

theorem Circle.neighboring (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth) (lo : D.r < g)
    (i j : I) (b c : Bool) (adj : succAt D.r (C.place T i b) = C.place T j c) :
    toll g D.r ≤ T.slack g i+T.slack g j := by
  apply (toll_spec hg _).mpr
  by_cases same : i=j
  · subst j
    have ne : c ≠ b := by
      intro q
      subst c
      exact (succ_spec (C.place_lt T i b)).2 adj
    have q : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    have t := C.one_around T gir i b
    rw [← adj,gap_succ (C.place_lt T i b),C.full_len T gir] at t
    omega
  · have t := C.next (C.place_lt T i b)
    rw [adj,C.site T,C.site T] at t
    have u := (T.R i).two (T.R j) b c (T.dis i j same) D.sub gir (Reach.edge t)
      (C.mates T gir lo i j b c adj)
    rw [C.full_len T gir i,C.full_len T gir j] at u
    omega

end

end Multiplicidad.Pareja
