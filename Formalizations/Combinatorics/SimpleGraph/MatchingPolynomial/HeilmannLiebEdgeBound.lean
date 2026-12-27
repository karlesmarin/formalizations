/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MatchingPolynomial.HeilmannLiebBound
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# The edge-local Heilmann–Lieb bound

Let `B(G)` be the maximum over the edges `xy` of `√(dₓ - 1) + √(d_y - 1)`. If a finite tree has an
edge with both ends of degree at least `2`, then every eigenvalue of its adjacency matrix lies in
`[-B, B]`. If a finite connected graph is not a star, then its matching polynomial is real-rooted
with all roots in `[-B(G), B(G)]`. The hypothesis cannot be dropped: the star with `m ≥ 1` leaves
has the eigenvalue `√m` and `B ≤ √(m - 1)`. The proof is a weighted Gershgorin bound with a test
weight rooted at an edge, transferred to graphs through the path tree.

## Main results

* `SimpleGraph.tree_charpoly_abs_le_edgeBound`: the bound for the adjacency eigenvalues of a tree with an interior edge
* `SimpleGraph.connected_matchingPoly_bounded_edgeBound_of_not_star`: the matching polynomial of a connected non-star graph is real-rooted with roots in `[-B, B]`
* `SimpleGraph.exists_interior_edge_iff_not_star`: for connected graphs, having an edge with both ends of degree at least 2 means not being a star
* `SimpleGraph.star_violates_edgeBound`: the bound fails for every star with at least one leaf

## References

* C. Marín, *Unfolding a Graph into a Tree: A Machine-Checked Proof of the Heilmann-Lieb Theorem in
  Lean 4*, Zenodo (2026), doi:10.5281/zenodo.20561831, `thm:edge`.
-/

@[expose] public section

namespace SimpleGraph

open Polynomial Matrix MSS

/-- The edge-local bound `max_{xy ∈ E} (√(dₓ - 1) + √(d_y - 1))` (it is `0` if there is no edge). -/
noncomputable def edgeBound {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] : ℝ :=
  ⨆ e : G.Dart, (√((G.degree e.fst : ℝ) - 1) + √((G.degree e.snd : ℝ) - 1))

theorem le_edgeBound {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {x y : W} (h : G.Adj x y) :
    √((G.degree x : ℝ) - 1) + √((G.degree y : ℝ) - 1) ≤ G.edgeBound :=
  le_ciSup (f := fun e : G.Dart => √((G.degree e.fst : ℝ) - 1) + √((G.degree e.snd : ℝ) - 1))
    (Set.finite_range _).bddAbove ⟨(x, y), h⟩

theorem edgeBound_le {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ x y, G.Adj x y → √((G.degree x : ℝ) - 1) + √((G.degree y : ℝ) - 1) ≤ B) :
    G.edgeBound ≤ B :=
  Real.iSup_le (fun e => h _ _ e.adj) hB

/-- **The test weight.** A tree with an edge `uv` whose ends have degree at least `2` carries a
positive weight whose weighted row sums are at most `B` times the weight, for any `B` bounding
`√(dₓ - 1) + √(d_y - 1)` on the edges. -/
theorem exists_edge_weight {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : F.IsTree) {u v : W} (huv : F.Adj u v)
    (hu : 2 ≤ F.degree u) (hv : 2 ≤ F.degree v) {B : ℝ}
    (hB : ∀ x y, F.Adj x y → √((F.degree x : ℝ) - 1) + √((F.degree y : ℝ) - 1) ≤ B) :
    ∃ w : W → ℝ, (∀ x, 0 < w x) ∧ ∀ x, ∑ y ∈ F.neighborFinset x, w y ≤ B * w x := by
  classical
  -- the paths from the root `u`
  choose P hP huniq using fun x => hF.existsUnique_path u x
  let s : W → ℝ := fun x => if 2 ≤ F.degree x then √((F.degree x : ℝ) - 1) else 1
  have hs_two : ∀ x, 2 ≤ F.degree x → s x = √((F.degree x : ℝ) - 1) := fun x hx => ite_eq_left hx
  have hs_one : ∀ x, 1 ≤ s x := by
    intro x
    change 1 ≤ ite _ _ _
    split
    · next h =>
      have h2 : (2 : ℝ) ≤ F.degree x := by exact_mod_cast h
      rw [Real.one_le_sqrt]
      linarith
    · exact le_rfl
  have hs_pos : ∀ x, 0 < s x := fun x => lt_of_lt_of_le one_pos (hs_one x)
  let w : W → ℝ := fun x => ((P x).support.dropLast.map fun y => (s y)⁻¹).prod
  have hw_pos : ∀ x, 0 < w x := by
    intro x
    refine List.prod_pos (fun a ha => ?_)
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
    exact inv_pos.mpr (hs_pos y)
  have hPu : P u = Walk.nil := (huniq u _ Walk.IsPath.nil).symm
  have hwu : w u = 1 := by simp [w, hPu]
  -- along every edge one of the two root paths extends the other
  have hedge : ∀ {x y : W} (h : F.Adj x y),
      P y = (P x).concat h ∨ P x = (P y).concat h.symm := by
    intro x y h
    by_cases hy : y ∈ (P x).support
    · right
      have htake : (P x).takeUntil y hy = P y := huniq y _ ((hP x).takeUntil hy)
      have hx : x ∉ (P y).support := by
        rw [← htake]
        exact Walk.endpoint_notMem_support_takeUntil (hP x) hy h.ne
      exact (huniq x _ ((hP y).concat hx h.symm)).symm
    · exact Or.inl (huniq y _ ((hP x).concat hy h)).symm
  have hsupp : ∀ {x y : W} (h : F.Adj x y), P y = (P x).concat h →
      (P y).support = (P x).support ++ [y] := by
    intro x y h e
    rw [e, Walk.support_concat]
  have hw_child : ∀ {x y : W} (h : F.Adj x y), P y = (P x).concat h → w y = w x * (s x)⁻¹ := by
    intro x y h e
    have hsp : (P x).support.dropLast ++ [x] = (P x).support := by
      conv_rhs => rw [← List.dropLast_append_getLast (P x).support_ne_nil]
      rw [Walk.getLast_support]
    change (((P y).support.dropLast).map fun z => (s z)⁻¹).prod = _
    rw [hsupp h e, List.dropLast_concat]
    conv_lhs => rw [← hsp]
    rw [List.map_append, List.prod_append]
    simp [w]
  -- every vertex other than the root has a parent
  have hpar : ∀ x, x ≠ u → ∃ (p : W) (h : F.Adj p x), P x = (P p).concat h := by
    intro x hx
    have hnil : ¬ (P x).Nil := fun hn => hx hn.eq.symm
    have h := (P x).adj_penultimate hnil
    refine ⟨_, h, ?_⟩
    rcases hedge h with e | e
    · exact e
    · exfalso
      have hmem : (P x).penultimate ∈ (P x).support := Walk.getVert_mem_support _ _
      have htake : (P x).takeUntil _ hmem = P (P x).penultimate :=
        huniq _ _ ((hP x).takeUntil hmem)
      have h1 := (P x).length_takeUntil_le_length hmem
      rw [htake] at h1
      have h2 := congrArg Walk.length e
      rw [Walk.length_concat] at h2
      omega
  -- the neighbours of a non-root vertex: one parent, the others children
  have hchildren : ∀ {p x : W} (h : F.Adj p x), P x = (P p).concat h →
      ∀ y ∈ (F.neighborFinset x).erase p, ∃ h' : F.Adj x y, P y = (P x).concat h' := by
    intro p x h e y hy
    obtain ⟨hyp, hy⟩ := Finset.mem_erase.mp hy
    rw [mem_neighborFinset] at hy
    refine ⟨hy, (hedge hy).resolve_right (fun e' => hyp ?_)⟩
    exact (Walk.concat_inj (e'.symm.trans e)).1
  have hcard : ∀ {p x : W}, F.Adj p x →
      (((F.neighborFinset x).erase p).card : ℝ) = (F.degree x : ℝ) - 1 := by
    intro p x h
    have hp : p ∈ F.neighborFinset x := by
      rw [mem_neighborFinset]
      exact h.symm
    rw [Finset.card_erase_of_mem hp, card_neighborFinset_eq_degree]
    have h1 : 1 ≤ F.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨p, hp⟩
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hdiv : ∀ {p x : W}, F.Adj p x → ((F.degree x : ℝ) - 1) * (s x)⁻¹ = √((F.degree x : ℝ) - 1) := by
    intro p x h
    have h1 : 1 ≤ F.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨p, (mem_neighborFinset _ _ _).mpr h.symm⟩
    by_cases h2 : 2 ≤ F.degree x
    · rw [hs_two x h2, ← div_eq_mul_inv, Real.div_sqrt]
    · have h3 : F.degree x = 1 := by omega
      simp [h3]
  -- a parent has degree at least two
  have hdeg_par : ∀ {p x : W} (h : F.Adj p x), P x = (P p).concat h → 2 ≤ F.degree p := by
    intro p x h e
    by_cases hp : p = u
    · rw [hp]
      exact hu
    · obtain ⟨q, hq, eq⟩ := hpar p hp
      have hqx : q ≠ x := by
        intro hqx
        subst hqx
        have h1 := congrArg Walk.length e
        have h2 := congrArg Walk.length eq
        rw [Walk.length_concat] at h1 h2
        omega
      rw [← card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr ⟨q, (mem_neighborFinset _ _ _).mpr hq.symm,
        x, (mem_neighborFinset _ _ _).mpr h, hqx⟩
  -- the side of `v`
  have hPv : P v = (P u).concat huv := by
    refine (huniq v _ ((hP u).concat ?_ huv)).symm
    rw [hPu]
    simpa using huv.ne'
  have hPv1 : (P v).length = 1 := by
    rw [hPv, Walk.length_concat, hPu, Walk.length_nil]
  have hwv : w v = (s u)⁻¹ := by
    rw [hw_child huv hPv, hwu, one_mul]
  have hsuppu : (P u).support = [u] := by
    rw [hPu, Walk.support_nil]
  have hvu : v ∉ (P u).support := by
    rw [hsuppu]
    simpa using huv.ne'
  have hvv : v ∈ (P v).support := Walk.end_mem_support _
  let c : ℝ := s u * s v
  have hc : 0 < c := mul_pos (hs_pos u) (hs_pos v)
  let κ : W → ℝ := fun x => if v ∈ (P x).support then c else 1
  have hκ_pos : ∀ x, 0 < κ x := by
    intro x
    change 0 < ite _ _ _
    split
    · exact hc
    · exact one_pos
  have hκ_child : ∀ {x y : W} (h : F.Adj x y), P y = (P x).concat h → y ≠ v → κ y = κ x := by
    intro x y h e hy
    have hiff : v ∈ (P y).support ↔ v ∈ (P x).support := by
      rw [hsupp h e, List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.resolve_right (Ne.symm hy), Or.inl⟩
    exact if_congr hiff rfl rfl
  refine ⟨fun x => κ x * w x, fun x => mul_pos (hκ_pos x) (hw_pos x), fun x => ?_⟩
  dsimp only
  by_cases hxu : x = u
  · -- the row of `u`
    rw [hxu]
    have hvN : v ∈ F.neighborFinset u := (mem_neighborFinset _ _ _).mpr huv
    have hchild : ∀ y ∈ F.neighborFinset u, ∃ h : F.Adj u y, P y = (P u).concat h := by
      intro y hy
      rw [mem_neighborFinset] at hy
      refine ⟨hy, (hedge hy).resolve_right (fun e => ?_)⟩
      have h1 := congrArg Walk.length e
      rw [Walk.length_concat, hPu, Walk.length_nil] at h1
      omega
    have hκu : κ u = 1 := ite_eq_right hvu
    have hκv : κ v = c := ite_eq_left hvv
    have hrest : ∀ y ∈ (F.neighborFinset u).erase v, κ y * w y = (s u)⁻¹ := by
      intro y hy
      obtain ⟨hyv, hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨h, e⟩ := hchild y hy
      rw [hκ_child h e hyv, hw_child h e, hκu, hwu, one_mul, one_mul]
    have hvterm : κ v * w v = s v := by
      rw [hκv, hwv]
      have := (hs_pos u).ne'
      simp only [c]
      field_simp
    rw [← Finset.add_sum_erase _ _ hvN, Finset.sum_congr rfl hrest, Finset.sum_const,
      nsmul_eq_mul, hcard huv.symm, hdiv huv.symm, hvterm, hκu, hwu, mul_one, mul_one,
      hs_two v hv, add_comm]
    exact hB u v huv
  · obtain ⟨p, hp, e⟩ := hpar x hxu
    have hpN : p ∈ F.neighborFinset x := (mem_neighborFinset _ _ _).mpr hp.symm
    have hdp : 2 ≤ F.degree p := hdeg_par hp e
    have hwx : w x = w p * (s p)⁻¹ := hw_child hp e
    have hwp : w p = w x * s p := by
      have := (hs_pos p).ne'
      rw [hwx]
      field_simp
    by_cases hxv : x = v
    · -- the row of `v`
      subst x
      have hpu : p = u := (Walk.concat_inj (e.symm.trans hPv)).1
      have hrest : ∀ y ∈ (F.neighborFinset v).erase p, κ y * w y = 1 := by
        intro y hy
        obtain ⟨h, e'⟩ := hchildren hp e y hy
        have hκy : κ y = c := by
          refine ite_eq_left ?_
          rw [hsupp h e']
          exact List.mem_append_left _ hvv
        rw [hκy, hw_child h e', hwv]
        have := (hs_pos u).ne'
        have := (hs_pos v).ne'
        simp only [c]
        field_simp
      have hκv : κ v = c := ite_eq_left hvv
      have hvterm : κ v * w v = s v := by
        rw [hκv, hwv]
        have := (hs_pos u).ne'
        simp only [c]
        field_simp
      have hκu : κ u = 1 := ite_eq_right hvu
      rw [← Finset.add_sum_erase _ _ hpN, Finset.sum_congr rfl hrest, Finset.sum_const,
        nsmul_eq_mul, hcard hp, mul_one, hvterm, hpu, hκu, hwu, mul_one]
      have hbound := hB u v huv
      rw [← hs_two u hu, ← hs_two v hv] at hbound
      have hsq : s v * s v = (F.degree v : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ F.degree v := by exact_mod_cast hv
        rw [hs_two v hv, Real.mul_self_sqrt (by linarith)]
      have h1 : 1 ≤ s u * s v := one_le_mul_of_one_le_of_one_le (hs_one u) (hs_one v)
      nlinarith [mul_le_mul_of_nonneg_right hbound (hs_pos v).le]
    · -- every other row
      have hκp : κ x = κ p := hκ_child hp e hxv
      have hrest : ∀ y ∈ (F.neighborFinset x).erase p, κ y * w y = κ x * w x * (s x)⁻¹ := by
        intro y hy
        obtain ⟨h, e'⟩ := hchildren hp e y hy
        have hyv : y ≠ v := by
          intro hyv
          subst y
          have h1 := congrArg Walk.length e'
          rw [Walk.length_concat, hPv1, e, Walk.length_concat] at h1
          omega
        rw [hκ_child h e' hyv, hw_child h e', mul_assoc]
      have hpterm : κ p * w p = κ x * w x * s p := by
        rw [← hκp, hwp, mul_assoc]
      rw [← Finset.add_sum_erase _ _ hpN, Finset.sum_congr rfl hrest, Finset.sum_const,
        nsmul_eq_mul, hcard hp, hpterm]
      have hpos : 0 < κ x * w x := mul_pos (hκ_pos x) (hw_pos x)
      have hbound := hB p x hp
      rw [← hs_two p hdp] at hbound
      calc κ x * w x * s p + ((F.degree x : ℝ) - 1) * (κ x * w x * (s x)⁻¹)
          = κ x * w x * (s p + ((F.degree x : ℝ) - 1) * (s x)⁻¹) := by ring
        _ = κ x * w x * (s p + √((F.degree x : ℝ) - 1)) := by rw [hdiv hp]
        _ ≤ κ x * w x * B := mul_le_mul_of_nonneg_left hbound hpos.le
        _ = B * (κ x * w x) := by ring

/-- **Edge-local bound for trees.** If a finite tree has an edge `uv` with both ends of degree at
least `2`, every root `μ` of the characteristic polynomial of its adjacency matrix satisfies
`|μ| ≤ max_{xy ∈ E} (√(dₓ - 1) + √(d_y - 1))`. -/
theorem tree_charpoly_abs_le_edgeBound {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hint : ∃ u v, T.Adj u v ∧ 2 ≤ T.degree u ∧ 2 ≤ T.degree v)
    (μ : ℝ) (hμ : (T.adjMatrix ℝ).charpoly.IsRoot μ) : |μ| ≤ T.edgeBound := by
  obtain ⟨u, v, huv, hu, hv⟩ := hint
  obtain ⟨w, hw, hrow⟩ := exists_edge_weight T hT huv hu hv (B := T.edgeBound)
    (fun x y h => T.le_edgeBound h)
  refine collatzWielandt (T.adjMatrix ℝ) w T.edgeBound hw (fun i j => ?_) (fun i => ?_) μ hμ
  · rw [adjMatrix_apply]
    split <;> norm_num
  · have h : ∑ j, T.adjMatrix ℝ i j * w j = ∑ j ∈ T.neighborFinset i, w j :=
      adjMatrix_mulVec_apply T i w
    rw [h]
    exact hrow i

/-- The same bound, stated for the eigenvalues of the adjacency operator. -/
theorem tree_eigenvalue_abs_le_edgeBound {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hint : ∃ u v, T.Adj u v ∧ 2 ≤ T.degree u ∧ 2 ≤ T.degree v)
    (μ : ℝ) (hμ : Module.End.HasEigenvalue (Matrix.toLin' (T.adjMatrix ℝ)) μ) :
    |μ| ≤ T.edgeBound := by
  refine tree_charpoly_abs_le_edgeBound T hT hint μ ?_
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hμ
  exact hμ

/-- The matching polynomial of a tree with an interior edge has its roots in `[-B, B]`. -/
theorem tree_matchingPoly_bounded_edgeBound {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hint : ∃ u v, T.Adj u v ∧ 2 ≤ T.degree u ∧ 2 ≤ T.degree v) :
    BoundedBy T.matchingPoly T.edgeBound := by
  refine ⟨T.matchingPoly_forest_realRooted hT.isAcyclic, fun x hx => ?_⟩
  rw [T.matchingPoly_forest_eq_charpoly hT.isAcyclic] at hx
  exact tree_charpoly_abs_le_edgeBound T hT hint x hx

/-! ## Transfer to graphs through the path tree -/

/-- The path tree is connected. -/
theorem pathTree_connected {V : Type*} (G : SimpleGraph V) (u : V) : (G.pathTree u).Connected := by
  have h : ∀ (n : ℕ) (a : G.PathFrom u), a.2.1.length = n →
      (G.pathTree u).Reachable (G.pathTreeRoot u) a := by
    intro n
    induction n with
    | zero =>
      rintro ⟨v, p, hp⟩ hn
      cases p with
      | nil => exact Reachable.refl _
      | cons h q => simp at hn
    | succ n ih =>
      rintro ⟨v, p, hp⟩ hn
      cases p with
      | nil => simp at hn
      | cons h q =>
        obtain ⟨x, q', h', e⟩ := Walk.exists_cons_eq_concat h q
        have hp' : (q'.concat h').IsPath := e ▸ hp
        have hq' : q'.IsPath := ((Walk.isPath_concat h').mp hp').1
        have hlen : q'.length = n := by
          have := congrArg Walk.length e
          rw [Walk.length_concat] at this
          change (Walk.cons h q).length = n + 1 at hn
          omega
        have hadj : (G.pathTree u).Adj ⟨x, q', hq'⟩ ⟨v, Walk.cons h q, hp⟩ :=
          Or.inl ⟨h', e⟩
        exact (ih ⟨x, q', hq'⟩ hlen).trans hadj.reachable
  have : Nonempty (G.PathFrom u) := ⟨G.pathTreeRoot u⟩
  exact ⟨fun a b => (h _ a rfl).symm.trans (h _ b rfl)⟩

/-- A path-tree vertex has degree at most that of its endpoint (the vertexwise form of
`pathTree_degree_le`). -/
theorem pathTree_degree_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (p : G.PathFrom u)
    [Fintype ((G.pathTree u).neighborSet p)] :
    (G.pathTree u).degree p ≤ G.degree p.1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (Finset.card_le_card_of_injOn (fun b => b.1) ?_ ?_)
    (le_of_eq (card_neighborFinset_eq_degree G p.1))
  · intro b hb
    rw [Finset.mem_coe, mem_neighborFinset, pathTree_adj] at hb
    rw [Finset.mem_coe, mem_neighborFinset]
    rcases hb with ⟨he, _⟩ | ⟨he, _⟩
    · exact he
    · exact he.symm
  · have child_notin : ∀ {c : G.PathFrom u}, Grows p c → c.1 ∉ p.2.1.support := by
      rintro c ⟨he, hcw⟩
      exact ((Walk.isPath_concat he).mp (hcw ▸ c.2.2)).2
    have parent_in : ∀ {c : G.PathFrom u}, Grows c p → c.1 ∈ p.2.1.support := by
      rintro c ⟨he, hpw⟩
      rw [hpw, Walk.support_concat]
      exact List.mem_append_left _ c.2.1.end_mem_support
    intro b hb b' hb' hbb
    dsimp only at hbb
    rw [Finset.mem_coe, mem_neighborFinset, pathTree_adj] at hb hb'
    rcases hb with hcb | hpb <;> rcases hb' with hcb' | hpb'
    · obtain ⟨bv, bp⟩ := b
      obtain ⟨b'v, b'p⟩ := b'
      obtain ⟨he, hbw⟩ := hcb
      obtain ⟨he', hb'w⟩ := hcb'
      subst hbb
      congr 1
      exact Subtype.ext (by rw [hbw, hb'w])
    · exact absurd (show b.1 ∈ p.2.1.support from by rw [hbb]; exact parent_in hpb')
        (child_notin hcb)
    · exact absurd (show b'.1 ∈ p.2.1.support from by rw [← hbb]; exact parent_in hpb)
        (child_notin hcb')
    · exact Grows.parent_unique hpb hpb'

/-- **Edge-local Heilmann–Lieb bound.** If a finite connected graph has an edge with both ends of
degree at least `2`, its matching polynomial is real-rooted with all roots in
`[-B(G), B(G)]`, `B(G) = max_{xy ∈ E} (√(dₓ - 1) + √(d_y - 1))`. -/
theorem connected_matchingPoly_bounded_edgeBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hint : ∃ x y, G.Adj x y ∧ 2 ≤ G.degree x ∧ 2 ≤ G.degree y) :
    BoundedBy G.matchingPoly G.edgeBound := by
  classical
  obtain ⟨x, y, hxy, hx, hy⟩ := hint
  -- a second neighbour `a` of `x` and a second neighbour `b` of `y`
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ G.neighborFinset x, a ≠ y :=
    Finset.exists_mem_ne (by rw [card_neighborFinset_eq_degree]; omega) y
  obtain ⟨b, hb, hbx⟩ : ∃ b ∈ G.neighborFinset y, b ≠ x :=
    Finset.exists_mem_ne (by rw [card_neighborFinset_eq_degree]; omega) x
  rw [mem_neighborFinset] at ha hb
  -- the path tree rooted at `x`
  have h1 : (Walk.cons hxy Walk.nil).IsPath := by
    simp [hxy.ne]
  have h2 : (Walk.cons ha Walk.nil).IsPath := by
    simp [ha.ne]
  have h3 : ((Walk.cons hxy Walk.nil).concat hb).IsPath := by
    refine h1.concat ?_ hb
    simp [hbx, hb.ne']
  let r : G.PathFrom x := ⟨x, Walk.nil, Walk.IsPath.nil⟩
  let n1 : G.PathFrom x := ⟨y, Walk.cons hxy Walk.nil, h1⟩
  let n2 : G.PathFrom x := ⟨a, Walk.cons ha Walk.nil, h2⟩
  let n3 : G.PathFrom x := ⟨b, (Walk.cons hxy Walk.nil).concat hb, h3⟩
  have hr1 : (G.pathTree x).Adj r n1 := Or.inl ⟨hxy, rfl⟩
  have hr2 : (G.pathTree x).Adj r n2 := Or.inl ⟨ha, rfl⟩
  have h13 : (G.pathTree x).Adj n1 n3 := Or.inl ⟨hb, rfl⟩
  have hdr : 2 ≤ (G.pathTree x).degree r := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.one_lt_card.mpr ⟨n1, (mem_neighborFinset _ _ _).mpr hr1,
      n2, (mem_neighborFinset _ _ _).mpr hr2, fun h => hay ?_⟩
    exact (congrArg Sigma.fst h).symm
  have hd1 : 2 ≤ (G.pathTree x).degree n1 := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.one_lt_card.mpr ⟨r, (mem_neighborFinset _ _ _).mpr hr1.symm,
      n3, (mem_neighborFinset _ _ _).mpr h13, fun h => hbx ?_⟩
    exact (congrArg Sigma.fst h).symm
  have hT : (G.pathTree x).IsTree := ⟨pathTree_connected G x, pathTree_isAcyclic G x⟩
  have hbounded := tree_matchingPoly_bounded_edgeBound (G.pathTree x) hT ⟨r, n1, hr1, hdr, hd1⟩
  have hle : (G.pathTree x).edgeBound ≤ G.edgeBound := by
    refine edgeBound_le _ ?_ (fun p q hpq => ?_)
    · exact le_trans (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (G.le_edgeBound hxy)
    · have hG' : G.Adj p.1 q.1 := by
        rcases (pathTree_adj _ _).mp hpq with ⟨he, _⟩ | ⟨he, _⟩
        · exact he
        · exact he.symm
      refine le_trans (add_le_add ?_ ?_) (G.le_edgeBound hG')
      · refine Real.sqrt_le_sqrt (sub_le_sub_right ?_ 1)
        exact_mod_cast pathTree_degree_le_degree G x p
      · refine Real.sqrt_le_sqrt (sub_le_sub_right ?_ 1)
        exact_mod_cast pathTree_degree_le_degree G x q
  have hbounded' : BoundedBy (G.pathTree x).matchingPoly G.edgeBound :=
    ⟨hbounded.1, fun t ht => (hbounded.2 t ht).trans hle⟩
  have hdvd := connected_matchingPoly_dvd_pathTree G hG x
  rw [matchingPoly_inst_irrel _ _ (G.pathTree x) _ _] at hbounded'
  exact hbounded'.of_dvd (matchingPoly_monic (G.pathTree x)).ne_zero hdvd

/-! ## The hypothesis: "not a star", and it is necessary -/

/-- A connected graph with at least two vertices has an edge with both ends of degree at least `2`
if and only if it is not a star (no vertex lies on all the edges). -/
theorem exists_interior_edge_iff_not_star {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    (∃ x y, G.Adj x y ∧ 2 ≤ G.degree x ∧ 2 ≤ G.degree y) ↔
      ¬ ∃ c, ∀ x y, G.Adj x y → x = c ∨ y = c := by
  have two : ∀ {x a b : V}, G.Adj x a → G.Adj x b → a ≠ b → 2 ≤ G.degree x := by
    intro x a b ha hb hab
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr ⟨a, (mem_neighborFinset _ _ _).mpr ha,
      b, (mem_neighborFinset _ _ _).mpr hb, hab⟩
  -- a nonempty set closed under adjacency is everything
  have closed : ∀ (S : V → Prop) (a : V), S a → (∀ x y, S x → G.Adj x y → S y) → ∀ z, S z := by
    intro S a ha hS z
    obtain ⟨p⟩ := hG.preconnected a z
    induction p with
    | nil => exact ha
    | cons h p ih => exact ih (hS _ _ ha h)
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩ ⟨c, hc⟩
    have key : ∀ x y : V, G.Adj x y → 2 ≤ G.degree y → x = c → False := by
      intro x y hxy hy hxc
      rw [← card_neighborFinset_eq_degree] at hy
      obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hy) x
      rw [mem_neighborFinset] at hz
      rcases hc y z hz with h | h
      · exact hxy.ne (hxc.trans h.symm)
      · exact hzx (h.trans hxc.symm)
    rcases hc x y hxy with h | h
    · exact key x y hxy hy h
    · exact key y x hxy.symm hx h
  · intro hstar
    by_contra hno
    apply hstar
    by_cases hbig : ∃ c, 2 ≤ G.degree c
    · obtain ⟨c, hc⟩ := hbig
      have leaf : ∀ x y, G.Adj c x → G.Adj x y → y = c := by
        intro x y hcx hxy
        by_contra hyc
        exact hno ⟨c, x, hcx, hc, two hcx.symm hxy (Ne.symm hyc)⟩
      have hall : ∀ z, z = c ∨ G.Adj c z := by
        refine closed (fun z => z = c ∨ G.Adj c z) c (Or.inl rfl) (fun x y hx hxy => ?_)
        rcases hx with hx | hx
        · exact Or.inr (hx ▸ hxy)
        · exact Or.inl (leaf x y hx hxy)
      refine ⟨c, fun x y hxy => ?_⟩
      rcases hall x with hx | hx
      · exact Or.inl hx
      · exact Or.inr (leaf x y hx hxy)
    · obtain ⟨c⟩ := hG.nonempty
      have only : ∀ x a b, G.Adj x a → G.Adj x b → a = b := by
        intro x a b ha hb
        by_contra hab
        exact hbig ⟨x, two ha hb hab⟩
      refine ⟨c, fun x y hxy => ?_⟩
      have hall : ∀ z, z = x ∨ z = y := by
        refine closed (fun z => z = x ∨ z = y) x (Or.inl rfl) (fun a b ha hab => ?_)
        rcases ha with ha | ha
        · exact Or.inr (only x b y (ha ▸ hab) hxy)
        · exact Or.inl (only y b x (ha ▸ hab) hxy.symm)
      exact (hall c).imp Eq.symm Eq.symm

/-- **Edge-local Heilmann–Lieb bound, "not a star" form.** For a finite connected graph with at least
two vertices which is not a star, every root of the matching polynomial lies in `[-B(G), B(G)]`. -/
theorem connected_matchingPoly_bounded_edgeBound_of_not_star {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hstar : ¬ ∃ c, ∀ x y, G.Adj x y → x = c ∨ y = c) :
    BoundedBy G.matchingPoly G.edgeBound :=
  connected_matchingPoly_bounded_edgeBound G hG
    ((exists_interior_edge_iff_not_star G hG).mpr hstar)

/-- **The hypothesis is necessary.** The star with `m ≥ 1` leaves is a tree, `√m` is a root of the
characteristic polynomial of its adjacency matrix, and its edge bound is at most `√(m - 1) < √m`. -/
theorem star_violates_edgeBound (m : ℕ) (hm : 1 ≤ m) :
    (starGraph (0 : Fin (m + 1))).IsTree ∧
      ((starGraph (0 : Fin (m + 1))).adjMatrix ℝ).charpoly.IsRoot √(m : ℝ) ∧
      (starGraph (0 : Fin (m + 1))).edgeBound < √(m : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hspos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨isTree_starGraph _, ?_, ?_⟩
  · -- the eigenvector is `√m` at the centre and `1` at the leaves
    let v : Fin (m + 1) → ℝ := fun i => if i = 0 then √(m : ℝ) else 1
    have hv0 : v ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp only [v, ite_true, Pi.zero_apply] at h0
      exact hspos.ne' h0
    have hAv : (starGraph (0 : Fin (m + 1))).adjMatrix ℝ *ᵥ v = √(m : ℝ) • v := by
      ext i
      rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · have hN : (starGraph (0 : Fin (m + 1))).neighborFinset i = Finset.univ.erase 0 := by
          ext j
          rw [mem_neighborFinset, starGraph_adj, Finset.mem_erase, hi]
          exact ⟨fun h => ⟨h.1.symm, Finset.mem_univ j⟩, fun h => ⟨h.1.symm, Or.inl rfl⟩⟩
        have h1 : ∀ j ∈ Finset.univ.erase (0 : Fin (m + 1)), v j = 1 := by
          intro j hj
          exact ite_eq_right (Finset.mem_erase.mp hj).1
        rw [hN, Finset.sum_congr rfl h1]
        simp only [v, hi, ite_true, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
        rw [Real.mul_self_sqrt (by linarith)]
      · have hN : (starGraph (0 : Fin (m + 1))).neighborFinset i = {0} := by
          ext j
          rw [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
          constructor
          · rintro ⟨-, h | h⟩
            · exact absurd h hi
            · exact h
          · intro h
            exact ⟨h ▸ hi, Or.inr h⟩
        rw [hN, Finset.sum_singleton]
        simp [v, hi]
    have hdet : (Matrix.scalar (Fin (m + 1)) √(m : ℝ) -
        (starGraph (0 : Fin (m + 1))).adjMatrix ℝ).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
      rw [Matrix.sub_mulVec, hAv, sub_eq_zero]
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [IsRoot.def, Matrix.eval_charpoly]
    exact hdet
  · have hlt : √((m : ℝ) - 1) < √(m : ℝ) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    refine lt_of_le_of_lt (edgeBound_le _ (Real.sqrt_nonneg _) (fun x y h => ?_)) hlt
    have hc : (starGraph (0 : Fin (m + 1))).degree 0 = m := by
      rw [degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
    rw [starGraph_adj] at h
    obtain ⟨hne, hx | hy⟩ := h
    · have hy : y ≠ 0 := fun hy => hne (hx.trans hy.symm)
      rw [hx, degree_starGraph_of_ne_center hy, hc]
      simp
    · have hx : x ≠ 0 := fun hx => hne (hx.trans hy.symm)
      rw [hy, degree_starGraph_of_ne_center hx, hc]
      simp

end SimpleGraph
