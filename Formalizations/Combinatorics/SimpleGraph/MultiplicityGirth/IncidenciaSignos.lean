/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Incidencia

/-!
# Rango de la incidencia con signos de referencia

En un grafo simple, se permite multiplicar las dos incidencias de
cada arista por un mismo signo. Sobre cualquier cuerpo, un vector del
núcleo transpuesto que vale cero en un mismo vértice por componente
vale cero en todo el soporte. Por ello, toda matriz cuyas filas anula
esta incidencia tiene rango a lo sumo el primer número de Betti, con
la convención del artículo de descartar aislados. No se presupone que
el grafo sea bipartito.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Extensión de la cota de nulidad de incidencia a característica arbitraria para las diferencias de cuota fija.

## Main results

* `walk_zero`: La anulación se propaga sobre cualquier recorrido.
* `left_nullity`: A lo sumo un parámetro de núcleo transpuesto por componente.
* `row_rank`: El rango de las filas anuladas queda acotado por Betti.
-/

@[expose] public section

namespace Multiplicidad.FilasGrafo

open SimpleGraph Matrix Module Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] (K : Type) [Field K]
variable (H : SimpleGraph V) (P : Finset (Sym2 V))

def sign (e : Sym2 V) : K := if e ∈ P then -1 else 1

def weighted : Matrix H.support H.edgeSet K :=
  Matrix.of (fun x e => if x.val ∈ e.val then sign K P e.val else 0)

variable [Fintype H.support]

theorem weighted_pair (f : H.support → K) {x y : H.support}
    (a : (H.induce H.support).Adj x y) :
    ((weighted K H P)ᵀ.mulVecLin f) ⟨s(x.val,y.val),a⟩ =
      sign K P s(x.val,y.val) * (f x + f y) := by
  let c := sign K P s(x.val,y.val)
  have ne : x.val ≠ y.val := (show H.Adj x.val y.val from a).ne
  have pair (z : H.support) :
      (if z.val ∈ s(x.val,y.val) then c else 0) =
      (if z = x then c else 0) + (if z = y then c else 0) := by
    by_cases h : z.val = x.val
    · simp [Sym2.mem_iff,Subtype.ext_iff,h,ne]
    · simp [Sym2.mem_iff,Subtype.ext_iff,h]
  change (∑ z : H.support, (if z.val ∈ s(x.val,y.val) then c else 0) * f z) =
    c * (f x + f y)
  simp_rw [pair, add_mul, ite_mul, zero_mul]
  simp [Finset.sum_add_distrib,mul_add]

theorem walk_zero (f : H.support → K) (hf : (weighted K H P)ᵀ.mulVecLin f = 0)
    {x y : H.support} (w : (H.induce H.support).Walk x y) (hx : f x = 0) : f y = 0 := by
  induction w with
  | nil => exact hx
  | @cons x y _ a _ ih =>
    apply ih
    have eq := weighted_pair K H P f a
    rw [hf,hx,zero_add] at eq
    have ne : sign K P s(x.val,y.val) ≠ 0 := by
      unfold sign
      split <;> simp
    exact (mul_eq_zero.mp eq.symm).resolve_left ne

variable [Fintype (H.induce H.support).ConnectedComponent]

theorem left_nullity :
    finrank K (LinearMap.ker (weighted K H P)ᵀ.mulVecLin) ≤
      Fintype.card (H.induce H.support).ConnectedComponent := by
  let G := H.induce H.support
  have ex (c : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = c :=
    Quot.exists_rep c
  let r (c : G.ConnectedComponent) := (ex c).choose
  let D := LinearMap.ker (weighted K H P)ᵀ.mulVecLin
  let read : D →ₗ[K] (G.ConnectedComponent → K) :=
    { toFun := fun f c => f.val (r c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective read := by
    intro f g h
    apply Subtype.ext
    funext x
    have rel : G.Reachable (r (G.connectedComponentMk x)) x :=
      ConnectedComponent.exact (ex _).choose_spec
    obtain ⟨w⟩ := rel
    have start : (f-g : D).val (r (G.connectedComponentMk x)) = 0 :=
      sub_eq_zero.mpr (congrFun h _)
    exact sub_eq_zero.mp
      (walk_zero K H P _ (LinearMap.mem_ker.mp (f-g : D).property) w start)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi] at bound
  exact bound

variable [Fintype H.edgeSet]

theorem row_rank {ι : Type} [Fintype ι] (M : Matrix ι H.edgeSet K)
    (hf : weighted K H P * Mᵀ = 0) : M.rank ≤ betti H := by
  have cols := Matrix.rank_add_rank_le_card_of_mul_eq_zero hf
  rw [Matrix.rank_transpose] at cols
  have rows := (weighted K H P)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at rows
  change (weighted K H P)ᵀ.rank + _ = _ at rows
  rw [Matrix.rank_transpose] at rows
  have bound := left_nullity K H P
  unfold betti
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

end

end Multiplicidad.FilasGrafo
