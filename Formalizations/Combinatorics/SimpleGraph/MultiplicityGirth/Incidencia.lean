/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

/-!
# Rango de la incidencia en el soporte del grafo variable

Para un grafo simple finito se toman como filas solo los vértices incidentes y como
columnas las aristas. La nulidad sobre F₂ es a lo sumo m + c − v, contando componentes
en el grafo inducido sobre el soporte. Se demuestra por la constancia de los vectores
del núcleo transpuesto en cada componente, también si el grafo no es conexo. La
aplicación a familias de recorridos se demuestra en el módulo BettiVariable.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. Primer paso de prop:betti. No se presupone la dimensión del espacio de ciclos.

## Main results

* `nullity_le`: Cota del núcleo por el primer número de Betti.
* `incidence_bound`: Cuántas columnas de paridad cero puede haber.
-/

@[expose] public section

namespace Multiplicidad.Betti

open SimpleGraph Matrix Module
noncomputable section

variable {V : Type} [DecidableEq V]

/-- Incidencia sin orientación. -/
def pulse (x : V) (e : Sym2 V) : ZMod 2 := if x ∈ e then 1 else 0

def point (x y : V) : ZMod 2 := if x = y then 1 else 0

theorem pulse_pair (x : V) {u v : V} (hne : u ≠ v) :
    pulse x s(u,v) = point x u + point x v := by
  by_cases hu : x = u
  · subst x
    simp [pulse, point, Sym2.mem_iff, hne]
  · simp [pulse, point, Sym2.mem_iff, hu]

/-- El dominio de columnas solo contiene aristas presentes. -/
def incidence (H : SimpleGraph V) : Matrix H.support H.edgeSet (ZMod 2) :=
  fun x e => pulse x.1 e.1

def betti (H : SimpleGraph V) : ℕ :=
  Nat.card H.edgeSet + Nat.card (H.induce H.support).ConnectedComponent - Nat.card H.support

variable (H : SimpleGraph V) [Fintype H.support]

theorem on_edge (f : H.support → ZMod 2) {x y : H.support}
    (hxy : (H.induce H.support).Adj x y) :
    ((incidence H)ᵀ.mulVecLin f) ⟨s(x.val,y.val), hxy⟩ = f x + f y := by
  have hn : x.val ≠ y.val := (show H.Adj x.val y.val from hxy).ne
  change (∑ z : H.support, pulse z.val s(x.val,y.val) * f z) = _
  have pt (z w : H.support) : point z.val w.val = if z = w then 1 else 0 := by
    simp [point, Subtype.ext_iff]
  simp_rw [pulse_pair _ hn, pt, add_mul, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_add_distrib]

theorem constant_on_walk (f : LinearMap.ker (incidence H)ᵀ.mulVecLin)
    {x y : H.support} (p : (H.induce H.support).Walk x y) : f.val x = f.val y := by
  induction p with
  | nil => rfl
  | @cons x y _ a _ ih =>
    have hz := on_edge H f.val a
    rw [LinearMap.mem_ker.mp f.property] at hz
    have hsum : f.val x + f.val y = 0 := hz.symm
    exact (eq_neg_of_add_eq_zero_left hsum).trans ((ZModModule.neg_eq_self (f.val y)).trans ih)

variable [Fintype (H.induce H.support).ConnectedComponent]

theorem transpose_bound :
    finrank (ZMod 2) (LinearMap.ker (incidence H)ᵀ.mulVecLin) ≤
      Fintype.card (H.induce H.support).ConnectedComponent := by
  classical
  let K := H.induce H.support
  have ex (c : K.ConnectedComponent) : ∃ v, K.connectedComponentMk v = c :=
    ConnectedComponent.ind (fun u => ⟨u, rfl⟩) c
  let r (c : K.ConnectedComponent) := (ex c).choose
  let D := LinearMap.ker (incidence H)ᵀ.mulVecLin
  let read (f : D) (c : K.ConnectedComponent) := f.val (r c)
  have incl (f : D) (x : H.support) : read f (K.connectedComponentMk x) = f.val x := by
    have rel : K.Reachable (r (K.connectedComponentMk x)) x :=
      ConnectedComponent.exact (ex _).choose_spec
    obtain ⟨p⟩ := rel
    exact constant_on_walk H f p
  have inj : Function.Injective read := by
    intro f g h
    apply Subtype.ext
    funext x
    exact (incl f x).symm.trans ((congrFun h _).trans (incl g x))
  let _ : Fintype D := Fintype.ofFinite D
  have c := Fintype.card_le_of_injective read inj
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D), Fintype.card_fun, ZMod.card] at c
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c

variable [Fintype H.edgeSet]

theorem nullity_le :
    finrank (ZMod 2) (LinearMap.ker (incidence H).mulVecLin) ≤ betti H := by
  have col := (incidence H).mulVecLin.finrank_range_add_finrank_ker
  have row := (incidence H)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at col row
  change (incidence H).rank + _ = _ at col
  change (incidence H)ᵀ.rank + _ = _ at row
  rw [Matrix.rank_transpose] at row
  have bound := transpose_bound H
  unfold betti
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

theorem incidence_bound {ι : Type} [Fintype ι] (F : ι → H.edgeSet → ZMod 2)
    (inj : Function.Injective F) (zero : ∀ i, (incidence H).mulVecLin (F i) = 0) :
    Fintype.card ι ≤ 2 ^ betti H := by
  classical
  let D := LinearMap.ker (incidence H).mulVecLin
  let _ : Fintype D := Fintype.ofFinite D
  let f (i : ι) : D := ⟨F i, LinearMap.mem_ker.mpr (zero i)⟩
  have h : Function.Injective f := fun _ _ he => inj (congrArg Subtype.val he)
  have c := Fintype.card_le_of_injective f h
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card] at c
  exact c.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (nullity_le H))

end

end Multiplicidad.Betti
