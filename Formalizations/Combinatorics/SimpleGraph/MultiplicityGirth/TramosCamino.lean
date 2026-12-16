/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.IndicesCamino

/-!
# Tramos positivos disjuntos y sus fronteras

Cada inicio libre determina un conjunto no vacío de aristas del
camino, ninguna de ellas perteneciente a H, cuyos extremos están en el
soporte de H. La frontera módulo dos de cada tramo es la suma de sus
extremos. Se demuestra la disjunción por pares y se traslada la cota de
longitudes al número de aristas de los tramos efectivamente construidos.
La condición hamiltoniana solo entra en la cota de longitud total.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Construcción finita para las desigualdades de separación del empaquetamiento.

## Main results

* `interval_pulse`: Frontera por telescopado de una sección de un recorrido.
* `makeStrip`: Tramo asociado a cada inicio libre de un camino simple.
* `strip_disjoint`: Los tramos tienen conjuntos disjuntos de aristas.
* `strip_total`: Longitud total en términos del orden y del soporte.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open SimpleGraph Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {u v : V} {p : G.Walk u v}
variable {i j : Nat}

theorem interval_pulse (p : G.Walk u v) (x : V) (lo : i ≤ j) (hi : j ≤ p.length) :
    (∑ k ∈ Finset.Ico i j, pulse x (stepEdge p k)) =
      point x (p.getVert i) + point x (p.getVert j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this,ZModModule.add_self]
  | succ j ih =>
    by_cases same : i = j+1
    · simp [same,ZModModule.add_self]
    have a : i ≤ j := by omega
    have e := pulse_pair x (p.adj_getVert_succ (i := j) hi).ne
    change pulse x (stepEdge p j) = _ at e
    rw [Nat.Ico_succ_right_eq_insert_Ico a,Finset.sum_insert (by simp),e,ih a (by omega)]
    rw [add_comm (point x (p.getVert j) + _),add_assoc,← add_assoc (point x (p.getVert j)),
      ZModModule.add_self, zero_add]

structure Strip (G H : SimpleGraph V) where
  left : H.support
  right : H.support
  body : Finset (Sym2 V)
  ne : body.Nonempty
  inside : ∀ e ∈ body, e ∈ G.edgeSet
  outside : ∀ e ∈ body, e ∉ H.edgeSet
  boundary : ∀ x, (∑ e ∈ body, pulse x e) = point x left.val + point x right.val

omit [DecidableEq V] in
theorem gap_limit (hi : i ∈ free p H) (hj : j ∈ spanAt (marks p H) i) : j < p.length :=
  (Finset.mem_Ico.mp hj).2.trans_le (mem_marks.mp
    (next_bounds (Finset.mem_filter.mp hi).1).2.1).1

omit [DecidableEq V] in
theorem gap_clear (hi : i ∈ free p H) (hj : j ∈ spanAt (marks p H) i) :
    stepEdge p j ∉ H.edgeSet := by
  intro hit
  obtain ⟨le,lt⟩ := Finset.mem_Ico.mp hj
  obtain ⟨ini,notIn⟩ := Finset.mem_filter.mp hi
  have adj : H.Adj (p.getVert j) (p.getVert (j+1)) := hit
  have mark : j ∈ marks p H := mem_marks.mpr ⟨(gap_limit hi hj).le,adj.mem_support_left⟩
  have b := (next_bounds ini).2.2 j mark
  have eq : i = j := by omega
  exact notIn (eq.symm ▸ hit)

omit [DecidableEq V] in
theorem gap_inj (hp : p.IsPath) (hi : i ∈ free p H) :
    Set.InjOn (stepEdge p) (↑(spanAt (marks p H) i)) :=
  fun _ ha _ hb h => step_inj hp (gap_limit hi ha) (gap_limit hi hb) h

def makeStrip (hp : p.IsPath) (a : free p H) : Strip G H := by
  let i := a.val
  have ini : i ∈ starts (marks p H) := (Finset.mem_filter.mp a.property).1
  obtain ⟨lt,mark,_⟩ := next_bounds ini
  have startMem := (mem_marks.mp (mem_starts.mp ini).1).2
  obtain ⟨last,toMem⟩ := mem_marks.mp mark
  refine ⟨⟨p.getVert i,startMem⟩,⟨_,toMem⟩,(spanAt (marks p H) i).image (stepEdge p),?_,?_,?_,?_⟩
  · exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl,lt⟩)⟩
  · intro e he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact p.adj_getVert_succ (gap_limit a.property hj)
  · intro e he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact gap_clear a.property hj
  · intro x
    rw [Finset.sum_image (gap_inj hp a.property)]
    exact interval_pulse p x lt.le last

theorem strip_length (hp : p.IsPath) (a : free p H) :
    (makeStrip hp a).body.card = following (marks p H) a.val - a.val := by
  change ((spanAt (marks p H) a.val).image (stepEdge p)).card = _
  rw [Finset.card_image_of_injOn (gap_inj hp a.property)]
  simp [spanAt]

theorem strip_disjoint (hp : p.IsPath) {a b : free p H} (ne : a ≠ b) :
    Disjoint (makeStrip hp a).body (makeStrip hp b).body := by
  apply Finset.disjoint_left.mpr
  intro e hea heb
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hea
  obtain ⟨j,hj,eq'⟩ := Finset.mem_image.mp heb
  have id := step_inj hp (gap_limit a.property hi) (gap_limit b.property hj) (eq.trans eq'.symm)
  subst j
  have dis := gaps_disjoint (marks p H) (Finset.mem_filter.mp a.property).1
    (Finset.mem_filter.mp b.property).1 (fun h => ne (Subtype.ext h))
  exact Finset.disjoint_left.mp dis hi hj

theorem strip_total [Fintype V] (H : SimpleGraph V) (hp : p.IsHamiltonian) :
    Nat.card H.support + (∑ a : free p H, (makeStrip hp.isPath a).body.card) ≤
      Nat.card V + (free p H).card := by
  simp only [strip_length]
  rw [Finset.sum_coe_sort (free p H) (fun i => following (marks p H) i - i)]
  exact free_length H hp

end

end Multiplicidad.Tramos
