/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParejasFilas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SeparacionTramos

/-!
# Trazos cortos con un acorde propio

Dos trazos de igual frontera que suman menos de g aristas coinciden
si la cintura del ambiente es al menos g. Cuando cada trazo contiene
una arista que no figura en ningún otro y cada uno cuesta menos de g/4,
sus pares de extremos no pueden formar un rectángulo. Se deduce una cota
para su número en términos de los índices de los extremos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Forma en aristas de la exclusión de cuatro bloques y del argumento de centros.

## Main results

* `short_unique`: Unicidad de la conexión de coste corto entre dos extremos dados.
* `trace_square`: Cota para las conexiones con una arista identificadora.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Betti
open scoped ENat symmDiff

variable {V X Y : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
variable {g : Nat} {A B : Finset (Sym2 V)}

theorem edge_trace (h : G.Adj x y) : Trace G x y {s(x,y)} := by
  constructor
  · intro e he
    rw [Finset.mem_singleton.mp he]
    exact h
  · intro w
    rw [Finset.sum_singleton,pulse_pair w h.ne]

variable [Fintype V]

theorem short_unique (hg : (g : ℕ∞) ≤ G.egirth) (a : Trace G x y A) (b : Trace G x y B)
    (small : A.card + B.card < g) : A = B := by
  by_contra ne
  have large := closed_cost hg (a.join b.symm) (Finset.symmDiff_nonempty.mpr ne)
  have := diff_size A B
  omega

theorem trace_square [Fintype X] [Fintype Y] (hg : (g : ℕ∞) ≤ G.egirth)
    (row col : X → Y) (center : Y → V) (F : X → Finset (Sym2 V)) (e : X → Sym2 V)
    (path : ∀ a, Trace G (center (row a)) (center (col a)) (F a))
    (tag : ∀ a b, e a ∈ F b ↔ a = b) (small : ∀ a, 4*(F a).card < g) :
    (Fintype.card X)^2 ≤ 2*(Fintype.card Y)^3 := by
  have single : Function.Injective fun a => (row a,col a) := by
    intro a b eq
    obtain ⟨r,c⟩ := Prod.mk.inj eq
    have qa := path a
    rw [r,c] at qa
    have same := short_unique hg qa (path b) (by have := small a; have := small b; omega)
    exact (tag a b).mp (same ▸ (tag a a).mpr rfl)
  have side (a b : X) (r : row a = row b) :
      Trace G (center (col a)) (center (col b)) (F a ∆ F b) := by
    have ha := path a
    rw [r] at ha
    exact ha.symm.join (path b)
  apply incidence_square row col single
  intro a b c d r s ne ne' u v
  have left := side a b r
  rw [u,v] at left
  have eq := short_unique hg left (side c d s) (by
    have p := diff_size (F a) (F b)
    have q := diff_size (F c) (F d)
    have sa := small a
    have sb := small b
    have sc := small c
    have sd := small d
    omega)
  have hit : e a ∈ F c ∆ F d := by rw [← eq]; simp [Finset.mem_symmDiff,tag,ne]
  have first : a = c := by
    rcases Finset.mem_symmDiff.mp hit with ⟨h,_⟩|⟨h,_⟩
    · exact (tag a c).mp h
    · have ad := (tag a d).mp h
      have cd := single (Prod.ext s (u.symm.trans (congrArg col ad)))
      exact False.elim (ne' cd)
  have link := congrArg row first
  exact ⟨first,single (Prod.ext (r.symm.trans (link.trans s)) v)⟩

end Multiplicidad.Dispersion
