/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DistanciaPar

/-!
# Separación de un tramo y de dos tramos disjuntos

A cada tramo se le pueden permutar los extremos. Para un tramo y
una conexión entre sus extremos en H, la suma de longitudes es al menos
la cintura exigida en G. Para dos tramos disjuntos y conexiones entre
los extremos correspondientes vale la misma desigualdad con las cuatro
longitudes. Una arista del primer tramo sobrevive en la suma par, pues
ninguna arista suya está en H ni en el otro tramo. Las longitudes de
las conexiones se acotan en octavos de arista.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Desigualdades de separación del argumento de empaquetamiento sin hipótesis de distancias finitas entre componentes.

## Main results

* `Strip.one`: Cota para el cierre de un tramo.
* `Strip.two`: Cota para dos tramos con extremos orientados libremente.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad
open scoped symmDiff ENat

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {g a b : Nat}

def Strip.tip (R : Strip G H) (i : Bool) : V := if i then R.right.val else R.left.val

theorem Strip.marked (R : Strip G H) (i : Bool) : R.tip i ∈ H.support := by
  cases i
  · exact R.left.property
  · exact R.right.property

theorem Strip.trace (R : Strip G H) (i : Bool) : Trace G (R.tip i) (R.tip (!i)) R.body := by
  have h : Trace G R.left.val R.right.val R.body := ⟨R.inside,R.boundary⟩
  cases i
  · exact h
  · exact h.symm

variable [Fintype V]

theorem closed_cost {x : V} {A : Finset (Sym2 V)} (hg : (g : ℕ∞) ≤ G.egirth)
    (route : Trace G x x A) (ne : A.Nonempty) : g ≤ A.card :=
  (girth_iff _ _).mp hg A route.1 (fun z => (route.2 z).trans (ZModModule.add_self _)) ne

theorem Strip.one (R : Strip G H) (i : Bool) (sub : H ≤ G)
    (hg : (g : ℕ∞) ≤ G.egirth) (h : Reach H (R.tip i) (R.tip (!i)) a) :
    8*g ≤ 8*R.body.card + a := by
  obtain ⟨T,ht,d⟩ := h
  have cl := (R.trace i).join (ht.symm.lift sub)
  obtain ⟨e,he⟩ := R.ne
  have nz : (R.body ∆ T).Nonempty :=
    ⟨e,Finset.mem_symmDiff.mpr (Or.inl ⟨he,fun h => R.outside e he (ht.1 _ h)⟩)⟩
  have le := closed_cost hg cl nz
  have := diff_size R.body T
  omega

theorem Strip.two (R S : Strip G H) (i j : Bool) (dis : Disjoint R.body S.body)
    (sub : H ≤ G) (hg : (g : ℕ∞) ≤ G.egirth)
    (x : Reach H (R.tip i) (S.tip j) a)
    (y : Reach H (R.tip (!i)) (S.tip (!j)) b) :
    8*g ≤ 8*R.body.card + 8*S.body.card + a + b := by
  obtain ⟨T,ht,d⟩ := x
  obtain ⟨U,hu,f⟩ := y
  have back := ((hu.lift sub).join (S.trace j).symm).join (ht.symm.lift sub)
  have cl := (R.trace i).join back
  obtain ⟨e,he⟩ := R.ne
  have mt : e ∉ T := fun h => R.outside e he (ht.1 _ h)
  have mu : e ∉ U := fun h => R.outside e he (hu.1 _ h)
  have ms : e ∉ S.body := Finset.disjoint_left.mp dis he
  have survives : e ∈ R.body ∆ ((U ∆ S.body) ∆ T) := by
    simp [Finset.mem_symmDiff,he,mt,mu,ms]
  have low := closed_cost hg cl ⟨e,survives⟩
  have n₁ := diff_size U S.body
  have n₂ := diff_size (U ∆ S.body) T
  have n₃ := diff_size R.body ((U ∆ S.body) ∆ T)
  omega

end Multiplicidad.Tramos
