/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

/-!
# Spanning trees of finite multigraphs

Spanning trees of finite multigraphs given by a map from edge copies to unordered pairs, and the
effect on their number of adding a parallel copy, subdividing a copy, contracting a copy and gluing
two multigraphs at a vertex.

## Main results

* `Multitree.tau_addCopy`: adding a parallel copy of `e` adds the number of trees through `e`
* `Multitree.tau_subdiv`: subdividing a copy `e` gives `2 τ(G)` minus the number of trees through `e`
* `Multitree.tau_contract`: the trees of the contraction are the trees through the contracted copy
* `Multitree.tau_glue`: `τ(G₁ ∪ᵥ G₂) = τ(G₁) τ(G₂)`
* `Multitree.tau_le_maxTau`: `τ(G) ≤ T(m)`

## References

* C. Marín, *Maximum number of spanning trees of a multigraph with m edges: exact values for m ≤
  22*, Zenodo (2026), doi:10.5281/zenodo.24561280, `lem:cut`.
-/

@[expose] public section

namespace Multitree

open Finset

variable {V E : Type*}

/-- No edge is a loop. -/
def Loopless (G : E → Sym2 V) : Prop := ∀ e, ¬ (G e).IsDiag

/-- The edges in `S` join all the vertices: a property of vertices that every edge of `S` preserves
cannot separate two vertices. -/
def Spans (G : E → Sym2 V) (S : Set E) : Prop :=
  ∀ c : V → Prop, (∀ e ∈ S, ∀ a b, G e = s(a, b) → (c a ↔ c b)) → ∀ x y, c x → c y

/-- Connected multigraph. -/
def Conn (G : E → Sym2 V) : Prop := Nonempty V ∧ Spans G Set.univ

/-- A spanning tree: `|V| - 1` edge copies that join all the vertices. -/
def IsTree (G : E → Sym2 V) (T : Finset E) : Prop := T.card + 1 = Nat.card V ∧ Spans G T

open Classical in
/-- The spanning trees of `G`, as sets of edge copies. -/
noncomputable def trees [Fintype E] (G : E → Sym2 V) : Finset (Finset E) :=
  Finset.univ.filter (IsTree G)

/-- The number `τ(G)` of spanning trees. -/
noncomputable def tau [Fintype E] (G : E → Sym2 V) : ℕ := (trees G).card

/-- `T(m)`: the largest number of spanning trees of a connected loopless multigraph with `m` edges. -/
noncomputable def maxTau (m : ℕ) : ℕ :=
  sSup {t | ∃ n : ℕ, ∃ G : Fin m → Sym2 (Fin n), Loopless G ∧ Conn G ∧ tau G = t}

@[simp] theorem mem_trees [Fintype E] {G : E → Sym2 V} {T : Finset E} :
    T ∈ trees G ↔ IsTree G T := by
  classical simp [trees]

theorem Spans.mono {G : E → Sym2 V} {S S' : Set E} (h : Spans G S) (hs : S ⊆ S') : Spans G S' :=
  fun c hc => h c fun e he => hc e (hs he)

theorem Spans.iff {G : E → Sym2 V} {S : Set E} (h : Spans G S) {c : V → Prop}
    (hc : ∀ e ∈ S, ∀ a b, G e = s(a, b) → (c a ↔ c b)) (x y : V) : c x ↔ c y :=
  ⟨h c hc x y, h c hc y x⟩

/-! ### Comparison with Mathlib's connectivity -/

theorem spans_iff_preconnected (G : E → Sym2 V) (S : Set E) :
    Spans G S ↔ (SimpleGraph.fromEdgeSet (G '' S)).Preconnected := by
  constructor
  · intro h x y
    refine h (fun z => (SimpleGraph.fromEdgeSet (G '' S)).Reachable x z) ?_ x y
      (SimpleGraph.Reachable.refl x)
    intro e he a b hab
    by_cases hne : a = b
    · subst hne; exact Iff.rfl
    have hadj : (SimpleGraph.fromEdgeSet (G '' S)).Adj a b :=
      (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, he, hab⟩, hne⟩
    exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.reachable.symm⟩
  · intro h c hc x y hx
    obtain ⟨p⟩ := h x y
    induction p with
    | nil => exact hx
    | cons hadj p ih =>
      obtain ⟨⟨e, he, hab⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
      exact ih ((hc e he _ _ hab).1 hx)

/-- A set of edges that joins all vertices has at least `|V| - 1` elements. -/
theorem card_le_of_spans [Finite V] [Nonempty V] {G : E → Sym2 V} {T : Finset E}
    (h : Spans G T) : Nat.card V ≤ T.card + 1 := by
  classical
  have hc : (SimpleGraph.fromEdgeSet (G '' T)).Connected :=
    ⟨(spans_iff_preconnected G T).1 h⟩
  refine hc.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right ?_ 1)
  have hsub : (SimpleGraph.fromEdgeSet (G '' T)).edgeSet ⊆ ((T.image G : Finset _) : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, Finset.coe_image]
    exact Set.sdiff_subset
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le

theorem IsTree.nonempty_vert {G : E → Sym2 V} {T : Finset E} (h : IsTree G T) : Nonempty V := by
  have : 0 < Nat.card V := by have := h.1; omega
  exact (Nat.card_pos_iff.1 this).1

theorem IsTree.finite_vert {G : E → Sym2 V} {T : Finset E} (h : IsTree G T) : Finite V := by
  have : 0 < Nat.card V := by have := h.1; omega
  exact (Nat.card_pos_iff.1 this).2

/-- A spanning tree never holds two copies of the same pair. -/
theorem IsTree.injOn {G : E → Sym2 V} {T : Finset E} (h : IsTree G T) : Set.InjOn G T := by
  classical
  intro e he f hf hef
  by_contra hne
  have := h.finite_vert
  have := h.nonempty_vert
  have hsp : Spans G (T.erase e : Finset E) := by
    intro c hc
    refine h.2 c fun g hg a b hgab => ?_
    by_cases hge : g = e
    · subst hge
      exact hc f (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hne, hf⟩)) a b (hef ▸ hgab)
    · exact hc g (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hge, hg⟩)) a b hgab
  have h1 := card_le_of_spans hsp
  rw [Finset.card_erase_of_mem he] at h1
  have := Finset.card_pos.2 ⟨e, he⟩
  have := h.1
  omega

/-- The edge set of a spanning tree is a tree in the sense of Mathlib, on as many pairs as copies. -/
theorem IsTree.isTree_fromEdgeSet {G : E → Sym2 V} {T : Finset E} (h : IsTree G T)
    (hG : Loopless G) :
    Set.InjOn G T ∧ (SimpleGraph.fromEdgeSet (G '' T)).IsTree := by
  classical
  refine ⟨h.injOn, ?_⟩
  have := h.finite_vert
  have := h.nonempty_vert
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨(spans_iff_preconnected G T).1 h.2⟩, ?_⟩
  have hd : (G '' T) \ Sym2.diagSet = G '' T :=
    sdiff_eq_left.mpr (Set.disjoint_left.mpr fun x hx hxd => by
      obtain ⟨e, _, rfl⟩ := hx
      exact hG e hxd)
  rw [SimpleGraph.edgeSet_fromEdgeSet, hd, Nat.card_coe_set_eq, h.injOn.ncard_image,
    Set.ncard_coe_finset, h.1]

/-- Inside any spanning set of edge copies there is a spanning tree containing a given non-loop
copy of that set. -/
theorem exists_isTree_mem [Finite V] {G : E → Sym2 V} {S : Set E} (h : Spans G S) {e : E}
    (he : e ∈ S) (hd : ¬ (G e).IsDiag) : ∃ T : Finset E, IsTree G T ∧ ↑T ⊆ S ∧ e ∈ T := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, hab⟩ : ∃ a b, G e = s(a, b) := ⟨_, _, (Quot.out_eq (G e)).symm⟩
  have hne : a ≠ b := fun h' => hd (by rw [hab]; exact h')
  have : Nonempty V := ⟨a⟩
  have hc : (SimpleGraph.fromEdgeSet (G '' S)).Connected := ⟨(spans_iff_preconnected G S).1 h⟩
  have hle : SimpleGraph.edge a b ≤ SimpleGraph.fromEdgeSet (G '' S) :=
    SimpleGraph.fromEdgeSet_mono (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨e, he, by rw [hab, hx]⟩)
  have hac : (SimpleGraph.edge a b).IsAcyclic := by
    have := (SimpleGraph.isAcyclic_bot (V := V)).sup_edge_of_not_reachable
      (u := a) (v := b) (by simpa using hne)
    simpa using this
  obtain ⟨F, hle', hFle, hF⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hle hac
  have hpre : ∀ x : F.edgeFinset, ∃ g ∈ S, G g = (x : Sym2 V) ∧
      ((x : Sym2 V) = s(a, b) → g = e) := by
    intro ⟨x, hx⟩
    by_cases hx' : x = s(a, b)
    · exact ⟨e, he, hab.trans hx'.symm, fun _ => rfl⟩
    · have : x ∈ (SimpleGraph.fromEdgeSet (G '' S)).edgeSet :=
        SimpleGraph.edgeSet_mono hFle (SimpleGraph.mem_edgeFinset.1 hx)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this
      obtain ⟨g, hg, hgx⟩ := this.1
      exact ⟨g, hg, hgx, fun h' => absurd h' hx'⟩
  choose g hgS hgG hge using hpre
  have hinj : Function.Injective g := fun x y hxy =>
    Subtype.ext (by rw [← hgG x, ← hgG y, hxy])
  refine ⟨Finset.univ.image g, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
      Nat.card_eq_fintype_card]
    exact hF.card_edgeFinset
  · rw [spans_iff_preconnected]
    refine hF.connected.preconnected.mono ?_
    intro x y hxy
    have hx : s(x, y) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.2 hxy
    exact (SimpleGraph.fromEdgeSet_adj _).2
      ⟨⟨g ⟨_, hx⟩, by simp, hgG _⟩, hxy.ne⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hgS y
  · have hx : s(a, b) ∈ F.edgeFinset :=
      SimpleGraph.mem_edgeFinset.2 (hle' ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
    exact Finset.mem_image.2 ⟨⟨_, hx⟩, Finset.mem_univ _, hge _ rfl⟩

/-! ### Isomorphic multigraphs -/

theorem isTree_congr {V' E' : Type*} {G : E → Sym2 V} {G' : E' → Sym2 V'} (σ : V ≃ V')
    (ε : E ≃ E') (h : ∀ e, G' (ε e) = (G e).map σ) (T : Finset E) :
    IsTree G' (T.map ε.toEmbedding) ↔ IsTree G T := by
  unfold IsTree
  rw [Finset.card_map, Nat.card_congr σ]
  refine and_congr_right fun _ => ⟨fun hs c hc x y hx => ?_, fun hs c hc x y hx => ?_⟩
  · have := hs (fun z => c (σ.symm z)) (fun e' he' a b hab => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 he')
      refine hc e he _ _ ?_
      have h2 := congrArg (Sym2.map σ.symm) hab
      rw [Equiv.toEmbedding_apply, h, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id] at h2
      simpa using h2) (σ x) (σ y) (by simpa using hx)
    simpa using this
  · have := hs (fun z => c (σ z)) (fun e he a b hab => by
      refine hc (ε e) (Finset.mem_coe.2 (Finset.mem_map_of_mem _ he)) _ _ ?_
      rw [h, hab, Sym2.map_mk]) (σ.symm x) (σ.symm y) (by simpa using hx)
    simpa using this

theorem tau_congr {V' E' : Type*} [Fintype E] [Fintype E'] {G : E → Sym2 V} {G' : E' → Sym2 V'}
    (σ : V ≃ V') (ε : E ≃ E') (h : ∀ e, G' (ε e) = (G e).map σ) : tau G' = tau G := by
  refine (Finset.card_equiv ε.finsetCongr fun T => ?_).symm
  simp only [mem_trees, Equiv.finsetCongr_apply]
  exact (isTree_congr σ ε h T).symm

/-! ### The maximum `T(m)` -/

theorem tau_le_choose [Fintype E] (G : E → Sym2 V) :
    tau G ≤ (Fintype.card E).choose (Nat.card V - 1) := by
  rw [tau, ← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_le_card fun T hT => ?_
  have h := (mem_trees.1 hT).1
  exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩

theorem bddAbove_tau (m : ℕ) :
    BddAbove {t | ∃ n : ℕ, ∃ G : Fin m → Sym2 (Fin n), Loopless G ∧ Conn G ∧ tau G = t} := by
  refine ⟨2 ^ m, ?_⟩
  rintro t ⟨n, G, _, _, rfl⟩
  refine (tau_le_choose G).trans ?_
  rw [Fintype.card_fin]
  exact Nat.choose_le_two_pow _ _

theorem conn_of_tau_pos [Fintype E] {G : E → Sym2 V} (h : 0 < tau G) : Conn G := by
  obtain ⟨T, hT⟩ := Finset.card_pos.1 h
  have hT' := mem_trees.1 hT
  exact ⟨hT'.nonempty_vert, hT'.2.mono (Set.subset_univ _)⟩

/-- Every loopless multigraph with `m` edges has at most `T(m)` spanning trees. -/
theorem tau_le_maxTau [Fintype E] {G : E → Sym2 V} (hG : Loopless G) {m : ℕ}
    (hm : Fintype.card E = m) : tau G ≤ maxTau m := by
  rcases Nat.eq_zero_or_pos (tau G) with h0 | hpos
  · omega
  have hconn := conn_of_tau_pos hpos
  obtain ⟨T, hT⟩ := Finset.card_pos.1 hpos
  have := (mem_trees.1 hT).finite_vert
  classical
  have := Fintype.ofFinite V
  have ε : E ≃ Fin m := Fintype.equivFinOfCardEq hm
  set σ := Fintype.equivFin V
  set G' : Fin m → Sym2 (Fin (Fintype.card V)) := fun i => (G (ε.symm i)).map σ with hG'
  have h : tau G' = tau G := tau_congr σ ε fun e => by simp [hG']
  refine le_csSup (bddAbove_tau m) ⟨_, G', ?_, ?_, h⟩
  · intro i hi
    exact hG (ε.symm i) ((Sym2.isDiag_map σ.injective).1 hi)
  · exact conn_of_tau_pos (h ▸ hpos)

/-- `T(m)` is attained: there is a connected loopless multigraph with `m` edges and `T(m)`
spanning trees. -/
theorem exists_tau_eq_maxTau (m : ℕ) :
    ∃ n : ℕ, ∃ G : Fin m → Sym2 (Fin n), Loopless G ∧ Conn G ∧ tau G = maxTau m := by
  refine Nat.sSup_mem (s := {t | ∃ n : ℕ, ∃ G : Fin m → Sym2 (Fin n),
    Loopless G ∧ Conn G ∧ tau G = t}) ?_ (bddAbove_tau m)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨_, 1, Fin.elim0, fun e => e.elim0, ⟨⟨0⟩, fun c _ x y hx => ?_⟩, rfl⟩
    rwa [Subsingleton.elim y x]
  · refine ⟨_, 2, fun _ => s(0, 1), fun _ h => by simp at h, ⟨⟨0⟩, fun c hc x y hx => ?_⟩, rfl⟩
    have h01 := hc ⟨0, hm⟩ (Set.mem_univ _) 0 1 rfl
    have : ∀ z : Fin 2, c z ↔ c 0 := fun z => by
      match z with
      | 0 => exact Iff.rfl
      | 1 => exact h01.symm
    exact (this y).2 ((this x).1 hx)

/-! ### Adding a parallel copy -/

/-- `G` with one more copy of the edge `e₀`. -/
def addCopy (G : E → Sym2 V) (e₀ : E) : Option E → Sym2 V := fun o => o.elim (G e₀) G

theorem Loopless.addCopy {G : E → Sym2 V} (h : Loopless G) (e₀ : E) : Loopless (addCopy G e₀) := by
  rintro (_ | e)
  · exact h e₀
  · exact h e

theorem isTree_addCopy_map (G : E → Sym2 V) (e₀ : E) (T : Finset E) :
    IsTree (addCopy G e₀) (T.map .some) ↔ IsTree G T := by
  unfold IsTree
  rw [Finset.card_map]
  refine and_congr_right fun _ => forall_congr' fun c => imp_congr_left ?_
  constructor
  · intro h e he a b hab
    exact h (some e) (Finset.mem_coe.2 (Finset.mem_map_of_mem _ he)) a b hab
  · intro h o ho a b hab
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ho)
    exact h e he a b hab

/-- Exchanging two parallel copies preserves the spanning trees. -/
theorem isTree_map_swap [DecidableEq E] {G : E → Sym2 V} {e f : E} (h : G e = G f)
    (T : Finset E) : IsTree G (T.map (Equiv.swap e f).toEmbedding) ↔ IsTree G T := by
  have hG : ∀ g, G (Equiv.swap e f g) = G g := by
    intro g
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  unfold IsTree
  rw [Finset.card_map]
  refine and_congr_right fun _ => forall_congr' fun c => imp_congr_left ?_
  constructor
  · intro hc g hg a b hab
    exact hc _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hg)) a b (by
      rw [Equiv.toEmbedding_apply, hG]; exact hab)
  · intro hc g hg a b hab
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hg)
    exact hc g' hg' a b (by rw [Equiv.toEmbedding_apply, hG] at hab; exact hab)

/-- Two parallel copies lie in the same number of spanning trees. -/
theorem card_filter_mem_eq [Fintype E] [DecidableEq E] {G : E → Sym2 V} {e f : E}
    (h : G e = G f) :
    ((trees G).filter (e ∈ ·)).card = ((trees G).filter (f ∈ ·)).card := by
  refine Finset.card_equiv (Equiv.swap e f).finsetCongr fun T => ?_
  simp only [Finset.mem_filter, mem_trees, Equiv.finsetCongr_apply, isTree_map_swap h]
  refine and_congr_right fun _ => ?_
  rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]

theorem tau_addCopy [Fintype E] [DecidableEq E] (G : E → Sym2 V) (e₀ : E) :
    tau (addCopy G e₀) = tau G + ((trees G).filter (e₀ ∈ ·)).card := by
  have h1 : ((trees (addCopy G e₀)).filter (none ∉ ·)).card = tau G := by
    have : (trees (addCopy G e₀)).filter (none ∉ ·) =
        (trees G).map (Finset.mapEmbedding .some).toEmbedding := by
      ext T'
      simp only [Finset.mem_filter, mem_trees, Finset.mem_map, RelEmbedding.coe_toEmbedding,
        Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨hT, hn⟩
        have : T'.eraseNone.map .some = T' := by
          rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
        exact ⟨T'.eraseNone, (isTree_addCopy_map G e₀ _).1 (by rwa [this]), this⟩
      · rintro ⟨T, hT, rfl⟩
        exact ⟨(isTree_addCopy_map G e₀ T).2 hT, by simp⟩
    rw [this, Finset.card_map, tau]
  have h2 : ((trees (addCopy G e₀)).filter (none ∈ ·)).card
      = ((trees G).filter (e₀ ∈ ·)).card := by
    have hpar : addCopy G e₀ none = addCopy G e₀ (some e₀) := rfl
    rw [card_filter_mem_eq hpar]
    have : (trees (addCopy G e₀)).filter (some e₀ ∈ ·) =
        ((trees G).filter (e₀ ∈ ·)).map (Finset.mapEmbedding .some).toEmbedding := by
      ext T'
      simp only [Finset.mem_filter, mem_trees, Finset.mem_map, RelEmbedding.coe_toEmbedding,
        Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨hT, he⟩
        have hn : none ∉ T' := fun hn =>
          Option.some_ne_none e₀ (hT.injOn (Finset.mem_coe.2 he) (Finset.mem_coe.2 hn) rfl)
        have : T'.eraseNone.map .some = T' := by
          rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
        exact ⟨T'.eraseNone, ⟨(isTree_addCopy_map G e₀ _).1 (by rwa [this]), by simpa using he⟩,
          this⟩
      · rintro ⟨T, ⟨hT, he⟩, rfl⟩
        exact ⟨(isTree_addCopy_map G e₀ T).2 hT, by simpa using he⟩
    rw [this, Finset.card_map]
  rw [tau, ← Finset.card_filter_add_card_filter_not (s := trees (addCopy G e₀)) (none ∈ ·),
    h1, h2, Nat.add_comm]

/-! ### Subdividing one copy -/

/-- `G` with the copy `e₀`, of ends `u` and `v`, replaced by a path of two edges through a new
vertex. -/
def subdiv [DecidableEq E] (G : E → Sym2 V) (e₀ : E) (u v : V) : Option E → Sym2 (Option V)
  | none => s(none, some v)
  | some e => if e = e₀ then s(some u, none) else (G e).map some

theorem Loopless.subdiv [DecidableEq E] {G : E → Sym2 V} (h : Loopless G) (e₀ : E) (u v : V) :
    Loopless (subdiv G e₀ u v) := by
  rintro (_ | e)
  · simp [Multitree.subdiv]
  · by_cases he : e = e₀
    · simp [Multitree.subdiv, he]
    · simp only [Multitree.subdiv, ite_eq_right he]
      exact fun hd => h e ((Sym2.isDiag_map (Option.some_injective V)).1 hd)

theorem sym2_map_some_eq {x : Sym2 V} {a b : Option V} (h : x.map some = s(a, b)) :
    ∃ a' b', a = some a' ∧ b = some b' ∧ x = s(a', b') := by
  induction x with | _ p q =>
  rw [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨p, q, h1.symm, h2.symm, rfl⟩
  · exact ⟨q, p, h2.symm, h1.symm, Sym2.eq_swap⟩

private theorem iff_of_sym2 {c : V → Prop} {u v a b : V} (h : s(u, v) = s(a, b))
    (huv : c u ↔ c v) : c a ↔ c b := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact huv.symm

/-- A set of copies containing the new second half of the subdivided edge is a tree of the
subdivision iff it comes from a tree of `G`. -/
theorem isTree_subdiv_insertNone [DecidableEq E] {G : E → Sym2 V} {e₀ : E} {u v : V}
    (h : G e₀ = s(u, v)) (T : Finset E) :
    IsTree (subdiv G e₀ u v) T.insertNone ↔ IsTree G T := by
  have hspan : Spans (subdiv G e₀ u v) T.insertNone ↔ Spans G T := by
    constructor
    · intro hs c hc x y hx
      refine hs (fun o => o.elim (c v) c) ?_ (some x) (some y) hx
      rintro (_ | e) he a b hab
      · exact iff_of_sym2 (c := fun o => o.elim (c v) c) (show s(none, some v) = s(a, b) from hab)
          Iff.rfl
      · rw [Finset.mem_coe, Finset.some_mem_insertNone] at he
        by_cases hee : e = e₀
        · simp only [subdiv, ite_eq_left hee] at hab
          exact iff_of_sym2 (c := fun o => o.elim (c v) c) hab (hc e₀ (hee ▸ he) u v h)
        · simp only [subdiv, ite_eq_right hee] at hab
          obtain ⟨a', b', rfl, rfl, hx'⟩ := sym2_map_some_eq hab
          exact hc e he a' b' hx'
    · intro hs c hc x y hx
      have hnv : c none ↔ c (some v) :=
        hc none (Finset.mem_coe.2 Finset.none_mem_insertNone) _ _ rfl
      have hcu : ∀ e ∈ T, ∀ a b, G e = s(a, b) → (c (some a) ↔ c (some b)) := by
        intro e he a b hab
        have hmem : some e ∈ (T.insertNone : Set (Option E)) :=
          Finset.mem_coe.2 (Finset.some_mem_insertNone.2 he)
        by_cases hee : e = e₀
        · have h1 : c (some u) ↔ c none :=
            hc (some e) hmem _ _ (by simp [subdiv, hee])
          refine iff_of_sym2 (c := fun z => c (some z)) ?_ (h1.trans hnv)
          rw [← h, ← hee]; exact hab
        · exact hc (some e) hmem _ _ (by simp [subdiv, ite_eq_right hee, hab, Sym2.map_mk])
      have key : ∀ o, c o ↔ c (some v) := by
        rintro (_ | z)
        · exact hnv
        · exact hs.iff (c := fun z => c (some z)) hcu z v
      exact (key y).2 ((key x).1 hx)
  constructor
  · intro ht
    have hsT := hspan.1 ht.2
    have hc := ht.1
    rw [Finset.card_insertNone] at hc
    have : Finite (Option V) := ht.finite_vert
    have : Finite V := Finite.of_injective _ (Option.some_injective V)
    rw [Finite.card_option] at hc
    exact ⟨by omega, hsT⟩
  · intro ht
    have := ht.finite_vert
    refine ⟨?_, hspan.2 ht.2⟩
    rw [Finset.card_insertNone, Finite.card_option, ht.1]

/-- A set of copies with the first half of the subdivided edge but not the second is a tree of the
subdivision iff, without that half, it is a tree of `G`. -/
theorem isTree_subdiv_map [DecidableEq E] {G : E → Sym2 V} {e₀ : E} {u v : V}
    (_h : G e₀ = s(u, v)) {T : Finset E} (he₀ : e₀ ∉ T) :
    IsTree (subdiv G e₀ u v) ((insert e₀ T).map .some) ↔ IsTree G T := by
  have hspan : Spans (subdiv G e₀ u v) ((insert e₀ T).map .some) ↔ Spans G T := by
    have hmem : ∀ e ∈ T, some e ∈ (((insert e₀ T).map .some : Finset _) : Set (Option E)) :=
      fun e he => Finset.mem_coe.2 (Finset.mem_map_of_mem _ (Finset.mem_insert_of_mem he))
    constructor
    · intro hs c hc x y hx
      refine hs (fun o => o.elim (c u) c) ?_ (some x) (some y) hx
      rintro o ho a b hab
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ho)
      change subdiv G e₀ u v (some e) = s(a, b) at hab
      rcases Finset.mem_insert.1 he with hee | heT
      · simp only [subdiv, ite_eq_left hee] at hab
        exact iff_of_sym2 (c := fun o => o.elim (c u) c) hab Iff.rfl
      · have hee : e ≠ e₀ := fun hee => he₀ (hee ▸ heT)
        simp only [subdiv, ite_eq_right hee] at hab
        obtain ⟨a', b', rfl, rfl, hx'⟩ := sym2_map_some_eq hab
        exact hc e heT a' b' hx'
    · intro hs c hc x y hx
      have hnu : c (some u) ↔ c none :=
        hc (some e₀) (Finset.mem_coe.2 (Finset.mem_map_of_mem _ (Finset.mem_insert_self _ _)))
          _ _ (by simp [subdiv])
      have hcu : ∀ e ∈ T, ∀ a b, G e = s(a, b) → (c (some a) ↔ c (some b)) := by
        intro e he a b hab
        have hee : e ≠ e₀ := fun hee => he₀ (hee ▸ he)
        exact hc (some e) (hmem e he) _ _ (by simp [subdiv, ite_eq_right hee, hab, Sym2.map_mk])
      have key : ∀ o, c o ↔ c (some u) := by
        rintro (_ | z)
        · exact hnu.symm
        · exact hs.iff (c := fun z => c (some z)) hcu z u
      exact (key y).2 ((key x).1 hx)
  have hcard : ((insert e₀ T).map .some).card = T.card + 1 := by
    rw [Finset.card_map, Finset.card_insert_of_notMem he₀]
  unfold IsTree
  rw [hspan, hcard]
  refine and_congr_left fun hs => ?_
  constructor
  · intro hc
    have : Finite (Option V) := (Nat.card_pos_iff.1 (hc ▸ Nat.succ_pos _)).2
    have : Finite V := Finite.of_injective _ (Option.some_injective V)
    rw [Finite.card_option] at hc
    omega
  · intro hc
    have : Finite V := (Nat.card_pos_iff.1 (hc ▸ Nat.succ_pos _)).2
    rw [Finite.card_option, hc]

/-- Subdividing a copy `e₀`: `τ(G') + #{trees through e₀} = 2 τ(G)`. -/
theorem tau_subdiv [Fintype E] [DecidableEq E] {G : E → Sym2 V} {e₀ : E} {u v : V}
    (h : G e₀ = s(u, v)) :
    tau (subdiv G e₀ u v) + ((trees G).filter (e₀ ∈ ·)).card = 2 * tau G := by
  have h1 : ((trees (subdiv G e₀ u v)).filter (none ∈ ·)).card = tau G := by
    refine (Finset.card_bij' (fun T' _ => T'.eraseNone) (fun T _ => T.insertNone)
      ?_ ?_ ?_ ?_).trans rfl
    · intro T' hT'
      obtain ⟨ht, hn⟩ := Finset.mem_filter.1 hT'
      have : T'.eraseNone.insertNone = T' := by
        rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hn]
      exact mem_trees.2 ((isTree_subdiv_insertNone h _).1 (this.symm ▸ mem_trees.1 ht))
    · intro T hT
      exact Finset.mem_filter.2 ⟨mem_trees.2 ((isTree_subdiv_insertNone h T).2 (mem_trees.1 hT)),
        Finset.none_mem_insertNone⟩
    · intro T' hT'
      have hn := (Finset.mem_filter.1 hT').2
      rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hn]
    · intro T _
      exact Finset.eraseNone_insertNone T
  have h2 : ((trees (subdiv G e₀ u v)).filter (none ∉ ·)).card
      = ((trees G).filter (e₀ ∉ ·)).card := by
    have hforce : ∀ T', IsTree (subdiv G e₀ u v) T' → none ∉ T' → some e₀ ∈ T' := by
      intro T' ht hn
      by_contra he
      have := ht.2 (fun o => o = none) (fun o ho a b hab => by
        rcases o with _ | e
        · exact absurd (Finset.mem_coe.1 ho) hn
        · have hee : e ≠ e₀ := fun hee => he (hee ▸ Finset.mem_coe.1 ho)
          simp only [subdiv, ite_eq_right hee] at hab
          obtain ⟨a', b', rfl, rfl, _⟩ := sym2_map_some_eq hab
          simp) none (some u) rfl
      simp at this
    refine Finset.card_bij' (fun T' _ => T'.eraseNone.erase e₀)
      (fun T _ => (insert e₀ T).map .some) ?_ ?_ ?_ ?_
    · intro T' hT'
      obtain ⟨ht, hn⟩ := Finset.mem_filter.1 hT'
      have he : e₀ ∈ T'.eraseNone := Finset.mem_eraseNone.2 (hforce T' (mem_trees.1 ht) hn)
      have : (insert e₀ (T'.eraseNone.erase e₀)).map .some = T' := by
        rw [Finset.insert_erase he, Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
      refine Finset.mem_filter.2 ⟨mem_trees.2 ?_, Finset.notMem_erase _ _⟩
      exact (isTree_subdiv_map h (Finset.notMem_erase _ _)).1 (this.symm ▸ mem_trees.1 ht)
    · intro T hT
      obtain ⟨ht, he⟩ := Finset.mem_filter.1 hT
      exact Finset.mem_filter.2 ⟨mem_trees.2 ((isTree_subdiv_map h he).2 (mem_trees.1 ht)),
        by simp⟩
    · intro T' hT'
      obtain ⟨ht, hn⟩ := Finset.mem_filter.1 hT'
      have he : e₀ ∈ T'.eraseNone := Finset.mem_eraseNone.2 (hforce T' (mem_trees.1 ht) hn)
      show (insert e₀ (T'.eraseNone.erase e₀)).map .some = T'
      rw [Finset.insert_erase he, Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
    · intro T hT
      have he := (Finset.mem_filter.1 hT).2
      show ((insert e₀ T).map .some).eraseNone.erase e₀ = T
      rw [Finset.eraseNone_map_some, Finset.erase_insert he]
  have h3 : tau (subdiv G e₀ u v) = tau G + ((trees G).filter (e₀ ∉ ·)).card := by
    rw [tau, ← Finset.card_filter_add_card_filter_not (s := trees (subdiv G e₀ u v)) (none ∈ ·),
      h1, h2]
  have h4 := Finset.card_filter_add_card_filter_not (s := trees G) (e₀ ∈ ·)
  rw [tau] at h3 ⊢
  unfold tau at h3 ⊢
  omega

/-! ### Contracting one edge -/

/-- The vertex map that identifies `y` with `x`. -/
def merge [DecidableEq V] {x y : V} (hxy : x ≠ y) (z : V) : {w : V // w ≠ y} :=
  if h : z = y then ⟨x, hxy⟩ else ⟨z, h⟩

/-- `G` with the copy `b`, of ends `x` and `y`, contracted. -/
def contract [DecidableEq V] (G : E → Sym2 V) (b : E) {x y : V} (hxy : x ≠ y) :
    {e : E // e ≠ b} → Sym2 {w : V // w ≠ y} :=
  fun e => (G e).map (merge hxy)

theorem spans_contract [DecidableEq V] [DecidableEq E] {G : E → Sym2 V} {b : E} {x y : V}
    (hxy : x ≠ y) (hb : G b = s(x, y)) (U : Finset {e : E // e ≠ b}) :
    Spans (contract G b hxy) U ↔
      Spans G (insert b (U.map (.subtype _)) : Finset E) := by
  have hmy : merge hxy y = ⟨x, hxy⟩ := dite_eq_left rfl
  have hmz : ∀ z : {w : V // w ≠ y}, merge hxy z.1 = z := fun z => dite_eq_right z.2
  constructor
  · intro hs c hc z z' hz
    have hcxy : c x ↔ c y :=
      hc b (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) x y hb
    have hm : ∀ w, c (merge hxy w).1 ↔ c w := by
      intro w
      unfold merge
      split_ifs with h
      · subst h; exact hcxy
      · exact Iff.rfl
    refine (hm z').1 (hs (fun w => c w.1) ?_ (merge hxy z) (merge hxy z') ((hm z).2 hz))
    intro e he a a' hab
    induction hG : G e.1 with | _ p q =>
    have h1 : c p ↔ c q := hc e.1 (Finset.mem_coe.2 (Finset.mem_insert_of_mem
      (Finset.mem_map_of_mem _ (Finset.mem_coe.1 he)))) p q hG
    unfold contract at hab
    rw [hG, Sym2.map_mk] at hab
    exact iff_of_sym2 (c := fun w : {w : V // w ≠ y} => c w.1) hab
      ((hm p).trans (h1.trans (hm q).symm))
  · intro hs c hc z z' hz
    have := hs (fun w => c (merge hxy w)) (fun e he a a' hab => by
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 he) with rfl | he'
      · have hx : merge hxy x = ⟨x, hxy⟩ := hmz ⟨x, hxy⟩
        refine iff_of_sym2 (c := fun w => c (merge hxy w)) (u := x) (v := y)
          (hb.symm.trans hab) ?_
        rw [hx, hmy]
      · obtain ⟨e', he'', rfl⟩ := Finset.mem_map.1 he'
        exact hc e' he'' _ _ (by
          unfold contract
          rw [show G e'.1 = s(a, a') from hab, Sym2.map_mk])) z.1 z'.1
      (by rwa [hmz])
    rwa [hmz] at this

theorem card_vert_contract [Finite V] (y : V) : Nat.card {w : V // w ≠ y} + 1 = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨y⟩
  omega

/-- The spanning trees of the contraction are the spanning trees of `G` through `b`. -/
theorem tau_contract [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : E → Sym2 V}
    {b : E} {x y : V} (hxy : x ≠ y) (hb : G b = s(x, y)) :
    tau (contract G b hxy) = ((trees G).filter (b ∈ ·)).card := by
  have key : ∀ U : Finset {e : E // e ≠ b},
      IsTree (contract G b hxy) U ↔ IsTree G (insert b (U.map (.subtype _))) := by
    intro U
    have hb' : b ∉ U.map (.subtype _) := by simp
    unfold IsTree
    rw [spans_contract hxy hb, Finset.card_insert_of_notMem hb', Finset.card_map,
      ← card_vert_contract y]
    exact and_congr_left fun _ => by omega
  have hsub : ∀ T : Finset E, (T.subtype (· ≠ b)).map (.subtype _) = T.erase b := by
    intro T
    rw [Finset.subtype_map, Finset.filter_ne']
  refine Finset.card_bij' (fun U _ => insert b (U.map (.subtype _)))
    (fun T _ => T.subtype (· ≠ b)) ?_ ?_ ?_ ?_
  · intro U hU
    exact Finset.mem_filter.2 ⟨mem_trees.2 ((key U).1 (mem_trees.1 hU)),
      Finset.mem_insert_self _ _⟩
  · intro T hT
    obtain ⟨ht, hbT⟩ := Finset.mem_filter.1 hT
    refine mem_trees.2 ((key _).2 ?_)
    rw [hsub, Finset.insert_erase hbT]
    exact mem_trees.1 ht
  · intro U _
    ext e
    simp [e.2]
  · intro T hT
    have hbT := (Finset.mem_filter.1 hT).2
    show insert b ((T.subtype (· ≠ b)).map (.subtype _)) = T
    rw [hsub, Finset.insert_erase hbT]

/-! ### Gluing two multigraphs at a vertex -/

section Glue

variable {V₁ V₂ E₁ E₂ : Type*} [DecidableEq V₂]

/-- The vertex of the glued graph coming from a vertex of the second one. -/
def inr₂ (v₁ : V₁) (v₂ : V₂) (z : V₂) : V₁ ⊕ {w : V₂ // w ≠ v₂} :=
  if h : z = v₂ then .inl v₁ else .inr ⟨z, h⟩

/-- `G₁ ∪ᵥ G₂`: the vertex `v₂` of the second graph is identified with `v₁`. -/
def glue (G₁ : E₁ → Sym2 V₁) (G₂ : E₂ → Sym2 V₂) (v₁ : V₁) (v₂ : V₂) :
    E₁ ⊕ E₂ → Sym2 (V₁ ⊕ {w : V₂ // w ≠ v₂}) :=
  Sum.elim (fun e => (G₁ e).map .inl) (fun e => (G₂ e).map (inr₂ v₁ v₂))

theorem inr₂_self (v₁ : V₁) (v₂ : V₂) : inr₂ v₁ v₂ v₂ = .inl v₁ := dite_eq_left rfl

theorem inr₂_injective (v₁ : V₁) (v₂ : V₂) : Function.Injective (inr₂ v₁ v₂) := by
  intro a b h
  unfold inr₂ at h
  split_ifs at h with ha hb hb
  · rw [ha, hb]
  · simpa using h

theorem Loopless.glue {G₁ : E₁ → Sym2 V₁} {G₂ : E₂ → Sym2 V₂} (h₁ : Loopless G₁)
    (h₂ : Loopless G₂) (v₁ : V₁) (v₂ : V₂) : Loopless (glue G₁ G₂ v₁ v₂) := by
  rintro (e | e)
  · exact fun h => h₁ e ((Sym2.isDiag_map Sum.inl_injective).1 h)
  · exact fun h => h₂ e ((Sym2.isDiag_map (inr₂_injective v₁ v₂)).1 h)

theorem spans_glue (G₁ : E₁ → Sym2 V₁) (G₂ : E₂ → Sym2 V₂) (v₁ : V₁) (v₂ : V₂)
    (T₁ : Finset E₁) (T₂ : Finset E₂) :
    Spans (glue G₁ G₂ v₁ v₂) (T₁.disjSum T₂ : Finset (E₁ ⊕ E₂)) ↔
      Spans G₁ T₁ ∧ Spans G₂ T₂ := by
  have hl : ∀ e ∈ T₁, ∀ a b, G₁ e = s(a, b) →
      glue G₁ G₂ v₁ v₂ (.inl e) = s(.inl a, .inl b) := by
    intro e _ a b h
    simp [glue, h]
  have hr : ∀ e, ∀ a b, G₂ e = s(a, b) →
      glue G₁ G₂ v₁ v₂ (.inr e) = s(inr₂ v₁ v₂ a, inr₂ v₁ v₂ b) := by
    intro e a b h
    simp [glue, h]
  constructor
  · intro hs
    constructor
    · intro c hc x y hx
      refine hs (Sum.elim c fun _ => c v₁) ?_ (.inl x) (.inl y) hx
      rintro (e | e) he a b hab
      · have he' := Finset.inl_mem_disjSum.1 (Finset.mem_coe.1 he)
        induction h : G₁ e with | _ p q =>
        refine iff_of_sym2 (c := Sum.elim c fun _ => c v₁) (u := .inl p) (v := .inl q) ?_
          (hc e he' p q h)
        rw [← hab, hl e he' p q h]
      · induction h : G₂ e with | _ p q =>
        have hm : ∀ z, Sum.elim c (fun _ => c v₁) (inr₂ v₁ v₂ z) ↔ c v₁ := by
          intro z
          unfold inr₂
          split_ifs <;> exact Iff.rfl
        refine iff_of_sym2 (c := Sum.elim c fun _ => c v₁) (u := inr₂ v₁ v₂ p)
          (v := inr₂ v₁ v₂ q) ?_ ((hm p).trans (hm q).symm)
        rw [← hab, hr e p q h]
    · intro c hc x y hx
      set c' : V₁ ⊕ {w : V₂ // w ≠ v₂} → Prop := Sum.elim (fun _ => c v₂) (fun w => c w.1)
        with hc'
      have hm : ∀ z, c' (inr₂ v₁ v₂ z) ↔ c z := by
        intro z
        unfold inr₂
        split_ifs with h
        · subst h; exact Iff.rfl
        · exact Iff.rfl
      refine (hm y).1 (hs c' ?_ (inr₂ v₁ v₂ x) (inr₂ v₁ v₂ y) ((hm x).2 hx))
      rintro (e | e) he a b hab
      · induction h : G₁ e with | _ p q =>
        refine iff_of_sym2 (c := c') (u := .inl p) (v := .inl q) ?_ Iff.rfl
        rw [← hab, hl e (Finset.inl_mem_disjSum.1 (Finset.mem_coe.1 he)) p q h]
      · have he' := Finset.inr_mem_disjSum.1 (Finset.mem_coe.1 he)
        induction h : G₂ e with | _ p q =>
        refine iff_of_sym2 (c := c') (u := inr₂ v₁ v₂ p) (v := inr₂ v₁ v₂ q) ?_
          ((hm p).trans ((hc e he' p q h).trans (hm q).symm))
        rw [← hab, hr e p q h]
  · rintro ⟨h1, h2⟩ c hc x y hx
    have c1 : ∀ a, c (.inl a) ↔ c (.inl v₁) := fun a =>
      h1.iff (c := fun z => c (.inl z)) (fun e he p q h =>
        hc (.inl e) (Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 he)) _ _ (hl e he p q h)) a v₁
    have c2 : ∀ a, c (inr₂ v₁ v₂ a) ↔ c (.inl v₁) := fun a => by
      rw [← inr₂_self v₁ v₂]
      exact h2.iff (c := fun z => c (inr₂ v₁ v₂ z)) (fun e he p q h =>
        hc (.inr e) (Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 he)) _ _ (hr e p q h)) a v₂
    have key : ∀ z, c z ↔ c (.inl v₁) := by
      rintro (a | ⟨a, ha⟩)
      · exact c1 a
      · have : inr₂ v₁ v₂ a = .inr ⟨a, ha⟩ := dite_eq_right ha
        exact this ▸ c2 a
    exact (key y).2 ((key x).1 hx)

omit [DecidableEq V₂] in
theorem card_vert_glue [Finite V₁] [Finite V₂] (v₂ : V₂) :
    Nat.card (V₁ ⊕ {w : V₂ // w ≠ v₂}) + 1 = Nat.card V₁ + Nat.card V₂ := by
  rw [Nat.card_sum, Nat.add_assoc, card_vert_contract v₂]

theorem isTree_glue [Finite V₁] [Finite V₂] {G₁ : E₁ → Sym2 V₁} {G₂ : E₂ → Sym2 V₂} {v₁ : V₁}
    {v₂ : V₂} (T₁ : Finset E₁) (T₂ : Finset E₂) :
    IsTree (glue G₁ G₂ v₁ v₂) (T₁.disjSum T₂) ↔ IsTree G₁ T₁ ∧ IsTree G₂ T₂ := by
  have : Nonempty V₁ := ⟨v₁⟩
  have : Nonempty V₂ := ⟨v₂⟩
  have hv := card_vert_glue (V₁ := V₁) v₂
  unfold IsTree
  rw [spans_glue, Finset.card_disjSum]
  constructor
  · rintro ⟨hc, h1, h2⟩
    have := card_le_of_spans h1
    have := card_le_of_spans h2
    exact ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩⟩
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    exact ⟨by omega, h1, h2⟩

/-- `τ(G₁ ∪ᵥ G₂) = τ(G₁) τ(G₂)`. -/
theorem tau_glue [Finite V₁] [Finite V₂] [Fintype E₁] [Fintype E₂] (G₁ : E₁ → Sym2 V₁)
    (G₂ : E₂ → Sym2 V₂) (v₁ : V₁) (v₂ : V₂) :
    tau (glue G₁ G₂ v₁ v₂) = tau G₁ * tau G₂ := by
  unfold tau
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun T _ => (T.toLeft, T.toRight)) (fun p _ => p.1.disjSum p.2)
    ?_ ?_ ?_ ?_
  · intro T hT
    have := mem_trees.1 hT
    rw [← Finset.toLeft_disjSum_toRight (u := T), isTree_glue] at this
    exact Finset.mem_product.2 ⟨mem_trees.2 this.1, mem_trees.2 this.2⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact mem_trees.2 ((isTree_glue _ _).2 ⟨mem_trees.1 h1, mem_trees.1 h2⟩)
  · intro T _
    exact Finset.toLeft_disjSum_toRight
  · intro p _
    simp

end Glue

end Multitree
