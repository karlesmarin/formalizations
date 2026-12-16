/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BettiVariable
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

/-!
# Coste de un grafo plano con sus recorridos de cara

Formalización combinatoria de prop:planar para un grafo simple finito no vacío
en su soporte. El dibujo se representa por sus caras en esferas separadas, una
por componente, mediante la identidad de Euler, un circuito de borde por cara y
una cara a cada lado orientado. Sirve para grafos variables sin puentes. Se deduce
el coste para cualquier longitud real no negativa, también si alguna arista
tiene longitud cero. La cota entera usa la cintura extendida de Mathlib.
No se postula que el borde sea un ciclo simple ni una cota para su longitud.
La equivalencia de un dibujo topológico con estos datos combinatorios queda
fuera del módulo. La agudeza sobre brazos paralelos se trata por separado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, hilo principal Prometeox. 16-12-2026. El rango se calcula con Betti.betti sobre los vértices incidentes. Hipótesis de representación explícitas.

## Main results

* `face_lower`: Un circuito facial contiene un ciclo y cuesta al menos lo exigido.
* `double_count`: Las orientaciones permiten cargar cada arista a lo sumo dos veces.
* `planar_cost`: Cota para el ínfimo sobre longitudes factibles.
* `planar_girth`: Cota entera para las aristas en función de la cintura.
* `variable_girth`: Cota para el grafo variable tomando la cintura del ambiente.
-/

@[expose] public section

namespace Multiplicidad.Planar

open SimpleGraph Multiplicidad.Betti
open scoped ENat
noncomputable section

variable {V F : Type} {H : SimpleGraph V}

def components (H : SimpleGraph V) : ℕ :=
  Nat.card (H.induce H.support).ConnectedComponent

/-- Datos de las caras del dibujo. Cada componente con aristas se dibuja en
su propia esfera. El circuito de una cara puede visitar más de una vez un vértice. -/
structure Drawing (H : SimpleGraph V) (F : Type) [Fintype F] where
  start : F → V
  rim : (f : F) → H.Walk (start f) (start f)
  circuit : ∀ f, (rim f).IsCircuit
  left : ∀ x y, H.Adj x y → F
  side : ∀ f x y (a : H.Adj x y), s(x,y) ∈ (rim f).edges →
    left x y a = f ∨ left y x a.symm = f
  euler : Nat.card H.support + Fintype.card F = Nat.card H.edgeSet + 2 * components H

variable [Fintype F] [DecidableEq V]

/-- Restricción de longitud de ciclo a la escala t. -/
def Feasible (H : SimpleGraph V) (t : ℝ) (w : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ H.edgeSet, 0 ≤ w e) ∧
  ∀ x (p : H.Walk x x), p.IsCycle → t ≤ ∑ e ∈ p.edges.toFinset, w e

theorem face_lower (D : Drawing H F) {t : ℝ} {w : Sym2 V → ℝ} (hw : Feasible H t w)
    (f : F) : t ≤ ∑ e ∈ (D.rim f).edges.toFinset, w e := by
  refine (hw.2 _ _ (D.circuit f).isCycle_cycleBypass).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact List.mem_toFinset.mpr ((D.rim f).edges_cycleBypass_subset_edges (List.mem_toFinset.mp he))
  · intro e he _
    exact hw.1 _ ((D.rim f).edges_subset_edgeSet (List.mem_toFinset.mp he))

omit [DecidableEq V] in
theorem face_count [Finite V] (D : Drawing H F) (ne : H.support.Nonempty) :
    betti H + 1 ≤ Fintype.card F := by
  have hn : Nonempty H.support := ne.to_subtype
  have hn' : Nonempty (H.induce H.support).ConnectedComponent :=
    hn.map (H.induce H.support).connectedComponentMk
  have hc : 0 < components H := Nat.card_pos
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,a⟩ := H.mem_support.mp hx
  have hf : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨D.left x y a⟩
  have h := D.euler
  unfold components at hc h
  unfold betti
  omega

variable [Fintype H.edgeSet]

omit [Fintype H.edgeSet] in
theorem two_sides (D : Drawing H F) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (Finset.univ.filter (fun f => e ∈ (D.rim f).edges.toFinset)).card ≤ 2 := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have a : H.Adj x y := he
    have sub : (Finset.univ.filter (fun f => s(x,y) ∈ (D.rim f).edges.toFinset)) ⊆
        ({D.left x y a, D.left y x a.symm} : Finset F) := by
      intro f hf
      have h := D.side f x y a (List.mem_toFinset.mp (Finset.mem_filter.mp hf).2)
      simpa only [Finset.mem_insert, Finset.mem_singleton, eq_comm (a := f)] using h
    exact (Finset.card_le_card sub).trans (Finset.card_le_two ..)

theorem double_count (D : Drawing H F) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    (∑ f : F, ∑ e ∈ (D.rim f).edges.toFinset, w e) ≤ 2 * ∑ e ∈ H.edgeFinset, w e := by
  classical
  let S (f : F) := (D.rim f).edges.toFinset
  have eq (f : F) : (∑ e ∈ S f, w e) =
      ∑ e ∈ H.edgeFinset, if e ∈ S f then w e else 0 := by
    rw [← Finset.sum_filter]
    have hx : H.edgeFinset.filter (fun e => e ∈ S f) = S f := by
      ext e
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((D.rim f).edges_subset_edgeSet
          (List.mem_toFinset.mp h)),h⟩⟩
    rw [hx]
  change (∑ f : F, ∑ e ∈ S f, w e) ≤ _
  simp_rw [eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw _ (mem_edgeFinset.mp he))
  exact_mod_cast two_sides D (mem_edgeFinset.mp he)

theorem planar_weight [Finite V] (D : Drawing H F) (ne : H.support.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) {w : Sym2 V → ℝ} (hw : Feasible H t w) :
    ((betti H : ℝ) + 1) * t ≤ 2 * ∑ e ∈ H.edgeFinset, w e := by
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun f _ => face_lower D hw f)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hf
  have hcard : (betti H : ℝ) + 1 ≤ Fintype.card F := by exact_mod_cast face_count D ne
  exact (mul_le_mul_of_nonneg_right hcard ht).trans (hf.trans (double_count D hw.1))

omit [Fintype H.edgeSet] in
theorem unit_weight {g : ℕ} (hg : (g : ℕ∞) ≤ H.egirth) :
    Feasible H g (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  intro x p hp
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,
    Walk.length_edges]
  exact_mod_cast ENat.natCast_le_natCast.mp (le_egirth.mp hg x p hp)

def cost (H : SimpleGraph V) [Fintype H.edgeSet] : ℝ :=
  sInf {c | ∃ w, Feasible H 1 w ∧ c = ∑ e ∈ H.edgeFinset, w e}

theorem planar_cost [Finite V] (D : Drawing H F) (ne : H.support.Nonempty) :
    ((betti H : ℝ) + 1) / 2 ≤ cost H := by
  have h : (↑(1 : ℕ) : ℕ∞) ≤ H.egirth :=
    le_trans (by norm_num : (↑(1 : ℕ) : ℕ∞) ≤ 3) H.three_le_egirth
  have u : Feasible H 1 (fun _ => 1) := by simpa using unit_weight h
  apply le_csInf
  · exact ⟨_, fun _ => 1, u, rfl⟩
  · rintro a ⟨w, hw, rfl⟩
    linarith [planar_weight D ne (by norm_num : (0 : ℝ) ≤ 1) hw]

theorem planar_girth [Finite V] (D : Drawing H F) (ne : H.support.Nonempty)
    {g : ℕ} (hg : (g : ℕ∞) ≤ H.egirth) :
    (betti H + 1) * g ≤ 2 * Nat.card H.edgeSet := by
  have h := planar_weight D ne (Nat.cast_nonneg _) (unit_weight hg)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, H.edgeFinset_card] at h
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast h

/-- El cálculo pasa directamente de la cintura del ambiente a la unión variable.
La no vacuidad se deduce de la existencia de dos elecciones distintas. -/
theorem variable_girth [Finite V] {ι : Type} [Nontrivial ι] {G : SimpleGraph V}
    (S : ι → Finset (Sym2 V)) (hs : ∀ i e, e ∈ S i → e ∈ G.edgeSet)
    (hinj : Function.Injective S) (D : Drawing (variableGraph S) F)
    {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) :
    (betti (variableGraph S) + 1) * g ≤ 2 * Nat.card (variableGraph S).edgeSet := by
  classical
  let _ : Fintype (variableGraph S).edgeSet := Fintype.ofFinite _
  have sub : variableGraph S ≤ G := by
    intro x y he
    obtain ⟨i, _, hi, _⟩ := he.1
    exact hs i _ hi
  have ne : (variableGraph S).support.Nonempty := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne ι
    by_contra hn
    apply hij
    apply hinj
    ext e
    apply flag_eq.mp
    apply fixed_off S hs _ i j
    intro he
    induction e using Sym2.ind with
    | _ x y => exact hn ⟨x, (show (variableGraph S).Adj x y from he).mem_support_left⟩
  exact planar_girth D ne (hg.trans (egirth_anti sub))

end

end Multiplicidad.Planar
