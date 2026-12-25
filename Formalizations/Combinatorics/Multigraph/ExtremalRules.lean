/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.Multigraph.SpanningTrees
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Tactic.Linarith

/-!
# Rules for multigraphs with the most spanning trees

The elementary rules that restrict the multigraphs with m edges and the largest number of spanning
trees: monotonicity, cut vertices, vertices of degree two and multiple edges.

## Main results

* `Multitree.maxTau_lt_succ`: `T(m+1) > T(m)` for `m ≥ 1`
* `Multitree.maxTau_mul_lt`: `T(a) T(b) < T(a+b)`
* `Multitree.tau_lt_maxTau_of_cutVertex`: a multigraph with a cut vertex is not extremal
* `Multitree.exists_simple_gt_of_cutVertex`: the same among simple graphs, `m ≥ 3`
* `Multitree.exists_nonsimple_gt_of_cutVertex`: the same among non-simple multigraphs
* `Multitree.tau_le_of_degree_two`: `τ(G) ≤ T(m-1) + T(m-2)` with a vertex of degree two
* `Multitree.multiplicity_improve`: a triple edge can be traded for a better multigraph
* `Multitree.no_triple_edge_of_extremal`: extremizers with `m ≥ 4` have multiplicities at most two
* `Multitree.multiple_edge_bound`: `(k-1) τ(G) ≤ k T(m-1)` for a pair of multiplicity `k ≥ 2`

## References

* C. Marín, *Maximum number of spanning trees of a multigraph with m edges: exact values for m ≤
  22*, Zenodo (2026), doi:10.5281/zenodo.24561280, `lem:mono`.
-/

@[expose] public section

namespace Multitree

open Finset

universe u₀ u₁

variable {V : Type u₀} {E : Type u₁}

/-- `G` stays connected after removing the vertex `x`. -/
def SpansAvoiding (G : E → Sym2 V) (x : V) : Prop :=
  ∀ c : V → Prop, (∀ e a b, G e = s(a, b) → a ≠ x → b ≠ x → (c a ↔ c b)) →
    ∀ y z, y ≠ x → z ≠ x → c y → c z

/-- Connected, and still connected after removing any vertex. -/
def Biconnected (G : E → Sym2 V) : Prop := Conn G ∧ ∀ x, SpansAvoiding G x

/-! ### Small values and monotonicity -/

theorem exists_isTree_of_conn [Finite V] {G : E → Sym2 V} (hG : Loopless G) (h : Conn G)
    (e : E) : ∃ T : Finset E, IsTree G T ∧ e ∈ T := by
  obtain ⟨T, hT, _, he⟩ := exists_isTree_mem h.2 (Set.mem_univ e) (hG e)
  exact ⟨T, hT, he⟩

theorem card_filter_mem_pos [Finite V] [Fintype E] [DecidableEq E] {G : E → Sym2 V}
    (hG : Loopless G) (h : Conn G) (e : E) : 0 < ((trees G).filter (e ∈ ·)).card := by
  obtain ⟨T, hT, he⟩ := exists_isTree_of_conn hG h e
  exact Finset.card_pos.2 ⟨T, Finset.mem_filter.2 ⟨mem_trees.2 hT, he⟩⟩

theorem maxTau_zero : maxTau 0 = 1 := by
  obtain ⟨n, G, _, hc, h⟩ := exists_tau_eq_maxTau 0
  have : Nonempty (Fin n) := hc.1
  have h0 : Spans G ((∅ : Finset (Fin 0)) : Set (Fin 0)) :=
    hc.2.mono fun e _ => e.elim0
  have h1 := card_le_of_spans h0
  have hn : 0 < n := Fin.pos_iff_nonempty.2 hc.1
  have hmem : (∅ : Finset (Fin 0)) ∈ trees G := by
    refine mem_trees.2 ⟨?_, h0⟩
    simp only [Finset.card_empty, Nat.card_eq_fintype_card, Fintype.card_fin] at h1 ⊢
    omega
  have hpos : 0 < tau G := Finset.card_pos.2 ⟨_, hmem⟩
  have hle := tau_le_choose G
  have : ∀ k, (0 : ℕ).choose k ≤ 1 := fun k => by cases k <;> simp
  have := this (Nat.card (Fin n) - 1)
  rw [Fintype.card_fin] at hle
  omega

/-- **Monotonicity**: `T(m + 1) > T(m)` for `m ≥ 1`. -/
theorem maxTau_lt_succ {m : ℕ} (hm : 1 ≤ m) : maxTau m < maxTau (m + 1) := by
  classical
  obtain ⟨n, G, hl, hc, h⟩ := exists_tau_eq_maxTau m
  have hpos := card_filter_mem_pos hl hc ⟨0, hm⟩
  have hle : tau (addCopy G ⟨0, hm⟩) ≤ maxTau (m + 1) :=
    tau_le_maxTau (hl.addCopy _) (by simp)
  rw [tau_addCopy] at hle
  omega

theorem maxTau_strictMonoOn : StrictMonoOn maxTau (Set.Ici 1) :=
  strictMonoOn_of_lt_add_one Set.ordConnected_Ici fun _ _ ha _ => maxTau_lt_succ ha

theorem maxTau_one : maxTau 1 = 1 := by
  obtain ⟨n, G, hl, hc, h⟩ := exists_tau_eq_maxTau 1
  have hpos : 0 < tau G := by
    obtain ⟨T, hT, _⟩ := exists_isTree_of_conn hl hc 0
    exact Finset.card_pos.2 ⟨T, mem_trees.2 hT⟩
  have hle := tau_le_choose G
  have : ∀ k, (1 : ℕ).choose k ≤ 1 := fun k => by
    rcases k with _ | _ | k <;> simp [Nat.choose_eq_zero_of_lt]
  have := this (Nat.card (Fin n) - 1)
  rw [Fintype.card_fin] at hle
  omega

/-! ### Moving one end of an edge across a cut vertex -/

section Move

variable {V₁ V₂ E₁ E₂ : Type*} [DecidableEq V₂]

/-- Take the edge `e = v₁u` of the first side of `G₁ ∪ᵥ G₂` and move its end `v₁` to a vertex `w`
of the second side. -/
def move [DecidableEq E₁] [DecidableEq E₂] (G₁ : E₁ → Sym2 V₁) (G₂ : E₂ → Sym2 V₂) (v₁ : V₁)
    (v₂ : V₂) (e : E₁) (u : V₁) (w : V₂) : E₁ ⊕ E₂ → Sym2 (V₁ ⊕ {z : V₂ // z ≠ v₂}) :=
  Function.update (glue G₁ G₂ v₁ v₂) (.inl e) s(.inl u, inr₂ v₁ v₂ w)

variable [DecidableEq E₁] [DecidableEq E₂] {G₁ : E₁ → Sym2 V₁} {G₂ : E₂ → Sym2 V₂} {v₁ u : V₁}
  {v₂ w : V₂} {e : E₁} {f : E₂}

theorem Loopless.move (h₁ : Loopless G₁) (h₂ : Loopless G₂) (hw : v₂ ≠ w) :
    Loopless (move G₁ G₂ v₁ v₂ e u w) := by
  intro g
  unfold Multitree.move
  rw [Function.update_apply]
  split_ifs
  · rw [show inr₂ v₁ v₂ w = .inr ⟨w, hw.symm⟩ from dite_eq_right hw.symm]
    simp
  · exact (h₁.glue h₂ v₁ v₂) g

/-- If `e` is avoided by some spanning tree of its side, moving it across the cut vertex strictly
increases the number of spanning trees. -/
theorem tau_glue_lt_tau_move [Finite V₁] [Finite V₂] [Fintype E₁] [Fintype E₂]
    (hu : G₁ e = s(v₁, u)) (hf : G₂ f = s(v₂, w))
    {T₀ : Finset E₁} (hT₀ : IsTree G₁ T₀) (he : e ∉ T₀) {T₂ : Finset E₂} (hT₂ : IsTree G₂ T₂)
    (hfT : f ∈ T₂) :
    tau (glue G₁ G₂ v₁ v₂) < tau (move G₁ G₂ v₁ v₂ e u w) := by
  set G := glue G₁ G₂ v₁ v₂ with hG
  set G' := move G₁ G₂ v₁ v₂ e u w with hG'
  have hne : ∀ g, g ≠ .inl e → G' g = G g := fun g hg => Function.update_of_ne hg _ _
  have he' : G' (.inl e) = s(.inl u, inr₂ v₁ v₂ w) := Function.update_self _ _ _
  have hinl : ∀ g ≠ e, ∀ a b, G₁ g = s(a, b) → G' (.inl g) = s(.inl a, .inl b) := by
    intro g hg a b hab
    rw [hne _ (by simpa using hg)]
    simp [hG, glue, hab]
  have hinr : ∀ g a b, G₂ g = s(a, b) → G' (.inr g) = s(inr₂ v₁ v₂ a, inr₂ v₁ v₂ b) := by
    intro g a b hab
    rw [hne _ (by simp)]
    simp [hG, glue, hab]
  have hsub : trees G ⊆ trees G' := by
    intro T hT
    have ht := mem_trees.1 hT
    refine mem_trees.2 ⟨ht.1, ?_⟩
    by_cases heT : .inl e ∈ T
    · intro c hc x y hx
      refine ht.2 c (fun g hg a b hab => ?_) x y hx
      by_cases hge : g = .inl e
      swap
      · exact hc g hg a b (by rw [hne g hge]; exact hab)
      have ht' := ht
      rw [← Finset.toLeft_disjSum_toRight (u := T), hG, isTree_glue] at ht'
      have h2 : c (inr₂ v₁ v₂ w) ↔ c (inr₂ v₁ v₂ v₂) :=
        ht'.2.2.iff (c := fun z => c (inr₂ v₁ v₂ z)) (fun d hd p q hpq =>
          hc (.inr d) (Finset.mem_coe.2 (Finset.mem_toRight.1 (Finset.mem_coe.1 hd))) _ _
            (hinr d p q hpq)) w v₂
      have h1 : c (.inl u) ↔ c (inr₂ v₁ v₂ w) := hc (.inl e) (Finset.mem_coe.2 heT) _ _ he'
      rw [inr₂_self] at h2
      have h3 : c (.inl v₁) ↔ c (.inl u) := (h1.trans h2).symm
      have h4 : G (.inl e) = s(.inl v₁, .inl u) := by simp [hG, glue, hu]
      rw [hge, h4, Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h3
      · exact h3.symm
    · intro c hc
      refine ht.2 c fun g hg a b hab => hc g hg a b ?_
      rw [hne g (fun h => heT (h ▸ Finset.mem_coe.1 hg))]
      exact hab
  have hcard2 : (T₂.erase f).card + 1 = T₂.card := Finset.card_erase_add_one hfT
  set Tn : Finset (E₁ ⊕ E₂) := (insert e T₀).disjSum (T₂.erase f) with hTn
  have hnew : IsTree G' Tn := by
    have : Nonempty V₁ := ⟨v₁⟩
    have : Nonempty V₂ := ⟨v₂⟩
    have hv := card_vert_glue (V₁ := V₁) v₂
    refine ⟨?_, ?_⟩
    · rw [hTn, Finset.card_disjSum, Finset.card_insert_of_notMem he]
      have := hT₀.1
      have := hT₂.1
      omega
    · intro c hc x y hx
      have c1 : ∀ a, c (.inl a) ↔ c (.inl v₁) := fun a =>
        hT₀.2.iff (c := fun z => c (.inl z)) (fun g hg p q hpq =>
          hc (.inl g) (Finset.mem_coe.2 (Finset.inl_mem_disjSum.2
            (Finset.mem_insert_of_mem (Finset.mem_coe.1 hg)))) _ _
            (hinl g (fun h => he (h ▸ Finset.mem_coe.1 hg)) p q hpq)) a v₁
      have hw' : c (inr₂ v₁ v₂ w) ↔ c (.inl v₁) := by
        have h1 : c (.inl u) ↔ c (inr₂ v₁ v₂ w) := hc (.inl e)
          (Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (Finset.mem_insert_self _ _))) _ _ he'
        exact h1.symm.trans (c1 u)
      have c2 : ∀ a, c (inr₂ v₁ v₂ a) ↔ c (.inl v₁) := fun a => by
        have := hT₂.2.iff (c := fun z => c (inr₂ v₁ v₂ z)) (fun g hg p q hpq => by
          by_cases hgf : g = f
          · rw [hgf, hf, Sym2.eq_iff] at hpq
            have h5 : c (inr₂ v₁ v₂ v₂) ↔ c (inr₂ v₁ v₂ w) := by
              rw [inr₂_self]; exact hw'.symm
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h5
            · exact h5.symm
          · exact hc (.inr g) (Finset.mem_coe.2 (Finset.inr_mem_disjSum.2
              (Finset.mem_erase.2 ⟨hgf, Finset.mem_coe.1 hg⟩))) _ _ (hinr g p q hpq)) a v₂
        rwa [inr₂_self] at this
      have key : ∀ z, c z ↔ c (.inl v₁) := by
        rintro (a | ⟨a, ha⟩)
        · exact c1 a
        · have : inr₂ v₁ v₂ a = .inr ⟨a, ha⟩ := dite_eq_right ha
          exact this ▸ c2 a
      exact (key y).2 ((key x).1 hx)
  have hold : ¬ IsTree G Tn := by
    intro h
    rw [hTn, hG, isTree_glue] at h
    have := h.2.1
    have := hT₂.1
    omega
  exact Finset.card_lt_card ⟨hsub, fun h => hold (mem_trees.1 (h (mem_trees.2 hnew)))⟩

end Move

/-! ### A cut vertex: products -/

/-- `T(a) T(b) < T(a + b)`. -/
theorem maxTau_mul_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    maxTau a * maxTau b < maxTau (a + b) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · rw [maxTau_one, one_mul, Nat.add_comm]
    exact maxTau_lt_succ hb
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rw [maxTau_one, mul_one]
    exact maxTau_lt_succ ha
  classical
  obtain ⟨n₁, G₁, hl₁, hc₁, h₁⟩ := exists_tau_eq_maxTau a
  obtain ⟨n₂, G₂, hl₂, hc₂, h₂⟩ := exists_tau_eq_maxTau b
  have h2 : 1 < tau G₁ := by
    have := maxTau_strictMonoOn (Set.self_mem_Ici) (show a ∈ Set.Ici 1 from ha) ha2
    rw [maxTau_one] at this
    omega
  obtain ⟨T₁, hT₁, T₀, hT₀, hne⟩ := Finset.one_lt_card.1 h2
  rw [mem_trees] at hT₁ hT₀
  obtain ⟨e, he1, he0⟩ : ∃ e ∈ T₁, e ∉ T₀ := by
    by_contra h
    push Not at h
    refine hne (Finset.eq_of_subset_of_card_le h ?_)
    have := hT₁.1
    have := hT₀.1
    omega
  obtain ⟨v₁, u, hu⟩ : ∃ p q, G₁ e = s(p, q) := ⟨_, _, (Quot.out_eq (G₁ e)).symm⟩
  have f : Fin b := ⟨0, hb⟩
  obtain ⟨T₂, hT₂, hfT⟩ := exists_isTree_of_conn hl₂ hc₂ f
  obtain ⟨v₂, w, hf⟩ : ∃ p q, G₂ f = s(p, q) := ⟨_, _, (Quot.out_eq (G₂ f)).symm⟩
  have hw : v₂ ≠ w := fun h => hl₂ f (by rw [hf]; exact h)
  have hlt := tau_glue_lt_tau_move hu hf hT₀ he0 hT₂ hfT
  rw [tau_glue, h₁, h₂] at hlt
  exact hlt.trans_le (tau_le_maxTau (hl₁.move hl₂ hw) (by simp))

/-- **Cut vertex, gluing form**: `τ(G₁ ∪ᵥ G₂) ≤ T(m₁) T(m₂) < T(m₁ + m₂)`. -/
theorem tau_glue_le_and_lt {V₁ V₂ E₁ E₂ : Type*} [DecidableEq V₂] [Finite V₁] [Finite V₂]
    [Fintype E₁] [Fintype E₂] {G₁ : E₁ → Sym2 V₁} {G₂ : E₂ → Sym2 V₂} (h₁ : Loopless G₁)
    (h₂ : Loopless G₂) (v₁ : V₁) (v₂ : V₂) {m₁ m₂ : ℕ} (hm₁ : Fintype.card E₁ = m₁)
    (hm₂ : Fintype.card E₂ = m₂) (p₁ : 1 ≤ m₁) (p₂ : 1 ≤ m₂) :
    tau (glue G₁ G₂ v₁ v₂) ≤ maxTau m₁ * maxTau m₂ ∧
      tau (glue G₁ G₂ v₁ v₂) < maxTau (m₁ + m₂) := by
  have h : tau (glue G₁ G₂ v₁ v₂) ≤ maxTau m₁ * maxTau m₂ := by
    rw [tau_glue]
    exact Nat.mul_le_mul (tau_le_maxTau h₁ hm₁) (tau_le_maxTau h₂ hm₂)
  exact ⟨h, h.trans_lt (maxTau_mul_lt p₁ p₂)⟩

/-! ### A cut vertex: decomposition -/

/-- A connected multigraph with a cut vertex is a gluing of two multigraphs with at least one edge
each. The side of the edges can be chosen so that a given edge lies in the second one. -/
theorem exists_glue_of_not_spansAvoiding [Finite V] [Fintype E] [DecidableEq E]
    {G : E → Sym2 V} (hG : Loopless G) (hc : Conn G) {x : V} (hx : ¬ SpansAvoiding G x)
    (g₀ : E) :
    ∃ (V₁ V₂ : Type u₀) (E₁ E₂ : Type u₁) (_ : DecidableEq V₂) (_ : Finite V₁) (_ : Finite V₂)
      (_ : Fintype E₁) (_ : Fintype E₂) (G₁ : E₁ → Sym2 V₁) (G₂ : E₂ → Sym2 V₂) (v₁ : V₁)
      (v₂ : V₂) (σ : V₁ ⊕ {w : V₂ // w ≠ v₂} ≃ V) (ε : E₁ ⊕ E₂ ≃ E),
      Loopless G₁ ∧ Loopless G₂ ∧ Conn G₁ ∧ Conn G₂ ∧ Nonempty E₁ ∧ Nonempty E₂ ∧
        (∀ d, G (ε d) = (glue G₁ G₂ v₁ v₂ d).map σ) ∧ ∃ d₂, ε (.inr d₂) = g₀ := by
  classical
  unfold SpansAvoiding at hx
  push Not at hx
  obtain ⟨c₀, hc₀, y₀, z₀, hy₀, hz₀, hcy, hcz⟩ := hx
  -- choose the side of `g₀`
  obtain ⟨c, hcr, ⟨y, hyx, hy⟩, ⟨z, hzx, hz⟩, hg₀⟩ : ∃ c : V → Prop,
      (∀ e a b, G e = s(a, b) → a ≠ x → b ≠ x → (c a ↔ c b)) ∧ (∃ y, y ≠ x ∧ c y) ∧
      (∃ z, z ≠ x ∧ ¬ c z) ∧ ∀ a ∈ G g₀, a ≠ x → ¬ c a := by
    by_cases h : ∃ a ∈ G g₀, a ≠ x ∧ c₀ a
    · obtain ⟨a, ha, hax, hca⟩ := h
      refine ⟨fun v => ¬ c₀ v, fun e p q h1 h2 h3 => not_congr (hc₀ e p q h1 h2 h3),
        ⟨z₀, hz₀, hcz⟩, ⟨y₀, hy₀, not_not_intro hcy⟩, fun b hb hbx => not_not_intro ?_⟩
      by_cases hab : a = b
      · exact hab ▸ hca
      · exact (hc₀ g₀ a b ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩) hax hbx).1 hca
    · push Not at h
      exact ⟨c₀, hc₀, ⟨y₀, hy₀, hcy⟩, ⟨z₀, hz₀, hcz⟩, h⟩
  set p : V → Prop := fun v => v ≠ x ∧ c v with hp
  have hpx : ¬ p x := fun h => h.1 rfl
  -- no edge joins the two sides
  have hsep : ∀ e a b, G e = s(a, b) → p a → b ≠ x → p b := fun e a b h ha hb =>
    ⟨hb, (hcr e a b h ha.1 hb).1 ha.2⟩
  have m1 : ∀ e : {e : E // ∃ a ∈ G e, p a}, ∀ a ∈ G e.1, a = x ∨ p a := by
    rintro ⟨e, a, ha, hpa⟩ b hb
    by_cases hbx : b = x
    · exact Or.inl hbx
    by_cases hab : a = b
    · exact Or.inr (hab ▸ hpa)
    exact Or.inr (hsep e a b ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩) hpa hbx)
  have m2 : ∀ e : {e : E // ¬ ∃ a ∈ G e, p a}, ∀ a ∈ G e.1, ¬ p a :=
    fun e a ha hpa => e.2 ⟨a, ha, hpa⟩
  set G₁ : {e : E // ∃ a ∈ G e, p a} → Sym2 {v : V // v = x ∨ p v} :=
    fun e => (G e.1).attachWith (m1 e) with hG₁
  set G₂ : {e : E // ¬ ∃ a ∈ G e, p a} → Sym2 {v : V // ¬ p v} :=
    fun e => (G e.1).attachWith (m2 e) with hG₂
  have val₁ : ∀ e, (G₁ e).map Subtype.val = G e.1 := fun e => Sym2.attachWith_map_subtypeVal _
  have val₂ : ∀ e, (G₂ e).map Subtype.val = G e.1 := fun e => Sym2.attachWith_map_subtypeVal _
  set x₁ : {v : V // v = x ∨ p v} := ⟨x, Or.inl rfl⟩ with hx₁
  set x₂ : {v : V // ¬ p v} := ⟨x, hpx⟩ with hx₂
  -- the vertices
  have hmem : ∀ w : {w : {v : V // ¬ p v} // w ≠ x₂}, ¬ (w.1.1 = x ∨ p w.1.1) := by
    intro w h
    rcases h with h | h
    · exact w.2 (Subtype.ext h)
    · exact w.1.2 h
  set f : {v : V // v = x ∨ p v} ⊕ {w : {v : V // ¬ p v} // w ≠ x₂} → V :=
    Sum.elim Subtype.val (fun w => w.1.1) with hf
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg _ (Subtype.ext h)
      · exact absurd ((show a.1 = b.1.1 from h) ▸ a.2) (hmem b)
      · exact absurd ((show a.1.1 = b.1 from h) ▸ b.2) (hmem a)
      · exact congrArg _ (Subtype.ext (Subtype.ext h))
    · intro v
      by_cases h : v = x ∨ p v
      · exact ⟨.inl ⟨v, h⟩, rfl⟩
      · push Not at h
        exact ⟨.inr ⟨⟨v, h.2⟩, fun he => h.1 (congrArg Subtype.val he)⟩, rfl⟩
  set σ := Equiv.ofBijective f hf_bij with hσ
  set ε : {e : E // ∃ a ∈ G e, p a} ⊕ {e : E // ¬ ∃ a ∈ G e, p a} ≃ E :=
    Equiv.sumCompl (fun e => ∃ a ∈ G e, p a) with hε
  have hfr : ∀ w : {v : V // ¬ p v}, f (inr₂ x₁ x₂ w) = w.1 := by
    intro w
    unfold inr₂
    split_ifs with h
    · rw [h]; rfl
    · rfl
  have hmap : ∀ d, G (ε d) = (glue G₁ G₂ x₁ x₂ d).map σ := by
    rintro (d | d)
    · show G d.1 = ((G₁ d).map Sum.inl).map f
      rw [Sym2.map_map]
      exact (val₁ d).symm
    · show G d.1 = ((G₂ d).map (inr₂ x₁ x₂)).map f
      rw [Sym2.map_map, show f ∘ inr₂ x₁ x₂ = Subtype.val from funext hfr]
      exact (val₂ d).symm
  have l1 : Loopless G₁ := fun e h => hG e.1 (by
    rw [← val₁ e]; exact (Sym2.isDiag_map Subtype.val_injective).2 h)
  have l2 : Loopless G₂ := fun e h => hG e.1 (by
    rw [← val₂ e]; exact (Sym2.isDiag_map Subtype.val_injective).2 h)
  -- both sides are connected
  have hconnU : Spans (glue G₁ G₂ x₁ x₂) Set.univ := by
    intro c' hc' a b ha
    have := hc.2 (fun v => c' (σ.symm v)) (fun e _ q r hqr => by
      have h1 := hmap (ε.symm e)
      rw [Equiv.apply_symm_apply, hqr] at h1
      have h2 := congrArg (Sym2.map σ.symm) h1
      rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id, Sym2.map_mk] at h2
      refine hc' (ε.symm e) ?_ _ _ h2.symm
      exact Set.mem_univ _) (σ a) (σ b) (by simpa using ha)
    simpa using this
  have hconn := (spans_glue G₁ G₂ x₁ x₂ Finset.univ Finset.univ).1 (by
    rw [Finset.univ_disjSum_univ, Finset.coe_univ]; exact hconnU)
  have ne₁ : Nonempty {e : E // ∃ a ∈ G e, p a} := by
    by_contra h
    have hyp : p y := ⟨hyx, hy⟩
    have := hc.2 (fun v => v = y) (fun e _ a b hab => by
      have ha : ¬ p a := fun hpa => h ⟨⟨e, a, hab ▸ Sym2.mem_mk_left _ _, hpa⟩⟩
      have hb : ¬ p b := fun hpb => h ⟨⟨e, b, hab ▸ Sym2.mem_mk_right _ _, hpb⟩⟩
      exact iff_of_false (fun h' => ha (h' ▸ hyp)) (fun h' => hb (h' ▸ hyp))) y x rfl
    exact hyx this.symm
  have ne₂ : Nonempty {e : E // ¬ ∃ a ∈ G e, p a} := by
    by_contra h
    have hzp : ¬ p z := fun h' => hz h'.2
    have hall : ∀ e : E, ∃ a ∈ G e, p a := fun e => by
      by_contra he
      exact h ⟨⟨e, he⟩⟩
    have := hc.2 (fun v => v = z) (fun e _ a b hab => by
      have key : ∀ q, q ∈ G e → q ≠ z := fun q hq hqz => by
        rcases m1 ⟨e, hall e⟩ q hq with h1 | h1
        · exact hzx (hqz ▸ h1)
        · exact hzp (hqz ▸ h1)
      exact iff_of_false (key a (hab ▸ Sym2.mem_mk_left _ _))
        (key b (hab ▸ Sym2.mem_mk_right _ _))) z x rfl
    exact hzx this.symm
  have hg₀' : ¬ ∃ a ∈ G g₀, p a := fun ⟨a, ha, hpa⟩ => hg₀ a ha hpa.1 hpa.2
  exact ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G₁, G₂, x₁, x₂, σ, ε, l1, l2, ⟨⟨x₁⟩, hconn.1.mono (Set.subset_univ _)⟩,
    ⟨⟨x₂⟩, hconn.2.mono (Set.subset_univ _)⟩, ne₁, ne₂, hmap, ⟨⟨g₀, hg₀'⟩, rfl⟩⟩

/-- A multigraph with a cut vertex has at least two edges. -/
theorem two_le_card_of_not_spansAvoiding [Finite V] [Fintype E] {G : E → Sym2 V}
    (hG : Loopless G) (hc : Conn G) {x : V} (hx : ¬ SpansAvoiding G x) : 2 ≤ Fintype.card E := by
  classical
  have g₀ : E := by
    refine Classical.choice (not_isEmpty_iff.1 fun h => hx fun c _ y z _ _ hy => ?_)
    exact hc.2 c (fun e => h.elim e) y z hy
  obtain ⟨V₁, V₂, E₁, E₂, _, _, _, _, _, G₁, G₂, v₁, v₂, σ, ε, _, _, _, _, n1, n2, _, _⟩ :=
    exists_glue_of_not_spansAvoiding hG hc hx g₀
  rw [← Fintype.card_congr ε, Fintype.card_sum]
  have := Fintype.card_pos (α := E₁)
  have := Fintype.card_pos (α := E₂)
  omega

/-- **Cut vertex.** A connected multigraph with `m` edges and a cut vertex has at most
`T(m₁) T(m₂)` spanning trees for some splitting `m = m₁ + m₂`, and less than `T(m)`: it is never
extremal. -/
theorem tau_lt_maxTau_of_cutVertex [Finite V] [Fintype E] {G : E → Sym2 V} (hG : Loopless G)
    (hc : Conn G) {x : V} (hx : ¬ SpansAvoiding G x) {m : ℕ} (hm : Fintype.card E = m) :
    (∃ m₁ m₂, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ = m ∧ tau G ≤ maxTau m₁ * maxTau m₂) ∧
      tau G < maxTau m := by
  classical
  have h2 := two_le_card_of_not_spansAvoiding hG hc hx
  have g₀ : E := Classical.choice (Fintype.card_pos_iff.1 (by omega))
  obtain ⟨V₁, V₂, E₁, E₂, _, _, _, _, _, G₁, G₂, v₁, v₂, σ, ε, l1, l2, _, _, n1, n2, hmap, _⟩ :=
    exists_glue_of_not_spansAvoiding hG hc hx g₀
  have ht : tau G = tau (glue G₁ G₂ v₁ v₂) := tau_congr σ ε hmap
  have hsum : Fintype.card E₁ + Fintype.card E₂ = m := by
    rw [← hm, ← Fintype.card_congr ε, Fintype.card_sum]
  have p1 := Fintype.card_pos (α := E₁)
  have p2 := Fintype.card_pos (α := E₂)
  have := tau_glue_le_and_lt l1 l2 v₁ v₂ rfl rfl p1 p2
  rw [hsum, ← ht] at this
  exact ⟨⟨_, _, p1, p2, hsum, this.1⟩, this.2⟩

/-! ### Multiple edges -/

/-- Removing all copies of one pair keeps a biconnected multigraph with three vertices connected. -/
theorem spans_ne_of_biconnected [Finite V] {G : E → Sym2 V} (h : Biconnected G)
    (hn : 3 ≤ Nat.card V) {e₀ : E} (he : ¬ (G e₀).IsDiag) : Spans G {e | G e ≠ G e₀} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨u, v, huv⟩ : ∃ p q, G e₀ = s(p, q) := ⟨_, _, (Quot.out_eq (G e₀)).symm⟩
  have hne : u ≠ v := fun h' => he (by rw [huv]; exact h')
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ ({u, v} : Finset V) := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (fun z (_ : z ∈ Finset.univ) => hall z)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Finset.card_pair hne] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  intro c hc
  have hr : ∀ r, (r = u ∨ r = v) → ∀ e a b, G e = s(a, b) → a ≠ r → b ≠ r → (c a ↔ c b) := by
    intro r hr e a b hab ha hb
    refine hc e (fun h' => ?_) a b hab
    rw [hab, huv] at h'
    have : r ∈ s(a, b) := by
      rw [h', Sym2.mem_iff]; exact hr
    rcases Sym2.mem_iff.1 this with h1 | h1
    · exact ha h1.symm
    · exact hb h1.symm
  have huz : c u ↔ c z :=
    ⟨h.2 v c (hr v (Or.inr rfl)) u z hne hz.2, h.2 v c (hr v (Or.inr rfl)) z u hz.2 hne⟩
  have hvz : c v ↔ c z :=
    ⟨h.2 u c (hr u (Or.inl rfl)) v z hne.symm hz.1, h.2 u c (hr u (Or.inl rfl)) z v hz.1 hne.symm⟩
  refine h.1.2 c fun e _ a b hab => ?_
  by_cases heq : G e = G e₀
  · rw [hab, huv, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huz.trans hvz.symm
    · exact hvz.trans huz.symm
  · exact hc e heq a b hab

/-- The trees through one of the parallel copies in `F` are disjoint for different copies. -/
theorem card_mul_le [Fintype E] [DecidableEq E] {G : E → Sym2 V} (F : Finset E) (f : E)
    (hF : ∀ g ∈ F, G g = G f) :
    F.card * ((trees G).filter (f ∈ ·)).card
      + ((trees G).filter fun T => ∀ g ∈ F, g ∉ T).card ≤ tau G := by
  have hsum : ∑ g ∈ F, ((trees G).filter (g ∈ ·)).card = F.card * ((trees G).filter (f ∈ ·)).card :=
    Finset.sum_const_nat fun g hg => card_filter_mem_eq (hF g hg)
  have hdisj : (F : Set E).PairwiseDisjoint fun g => (trees G).filter (g ∈ ·) := by
    intro g hg h hh hne
    refine Finset.disjoint_left.2 fun T h1 h2 => hne ?_
    obtain ⟨hT, hgT⟩ := Finset.mem_filter.1 h1
    have hhT := (Finset.mem_filter.1 h2).2
    exact (mem_trees.1 hT).injOn (Finset.mem_coe.2 hgT) (Finset.mem_coe.2 hhT)
      ((hF g hg).trans (hF h hh).symm)
  rw [← hsum, ← Finset.card_biUnion hdisj, tau, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
    exact Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
  · refine Finset.disjoint_left.2 fun T h1 h2 => ?_
    obtain ⟨g, hg, hgT⟩ := Finset.mem_biUnion.1 h1
    exact (Finset.mem_filter.1 h2).2 g hg (Finset.mem_filter.1 hgT).2

/-- **A multiple edge.** If the copy `e₀` belongs to a pair of multiplicity `k ≥ 2`, then
`(k - 1) τ(G) ≤ k T(m - 1)`, strictly if `G` is biconnected with at least three vertices. -/
theorem multiple_edge_bound [Finite V] [Fintype E] [DecidableEq V] {G : E → Sym2 V}
    (hG : Loopless G) (e₀ : E) {k m : ℕ}
    (hk : (Finset.univ.filter fun e => G e = G e₀).card = k) (hk2 : 2 ≤ k)
    (hm : Fintype.card E = m) :
    (k - 1) * tau G ≤ k * maxTau (m - 1) ∧
      (Biconnected G → 3 ≤ Nat.card V → (k - 1) * tau G < k * maxTau (m - 1)) := by
  classical
  set H : {e : E // e ≠ e₀} → Sym2 V := fun e => G e.1 with hH
  set F : Finset {e : E // e ≠ e₀} := Finset.univ.filter fun e => G e.1 = G e₀ with hFdef
  have hF : F.card = k - 1 := by
    have : F.map (.subtype _) = (Finset.univ.filter fun e => G e = G e₀).erase e₀ := by
      ext e
      simp [hFdef, and_comm]
    rw [← Finset.card_map, this, Finset.card_erase_of_mem (by simp), hk]
  have hiso : tau G = tau (addCopy H (Classical.choice
      (Finset.card_pos.1 (by omega : 0 < F.card)).to_subtype).1) := by
    set f := (Classical.choice (Finset.card_pos.1 (by omega : 0 < F.card)).to_subtype)
    have hf : G f.1.1 = G e₀ := (Finset.mem_filter.1 f.2).2
    refine tau_congr (Equiv.refl V) (Equiv.optionSubtypeNe e₀) fun o => ?_
    rcases o with _ | e
    · simp [addCopy, hH, hf]
    · simp [addCopy, hH]
  set f := (Classical.choice (Finset.card_pos.1 (by omega : 0 < F.card)).to_subtype)
  have hf : G f.1.1 = G e₀ := (Finset.mem_filter.1 f.2).2
  rw [tau_addCopy] at hiso
  set t := ((trees H).filter (f.1 ∈ ·)).card with ht
  have hcm := card_mul_le (G := H) F f.1 (fun g hg => (Finset.mem_filter.1 hg).2.trans hf.symm)
  rw [hF, ← ht] at hcm
  have hH_le : tau H ≤ maxTau (m - 1) := by
    refine tau_le_maxTau (fun e : {e : E // e ≠ e₀} => hG e.1) ?_
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hm]
  have hk' : k = (k - 1) + 1 := by omega
  have e1 : (k - 1) * tau G = (k - 1) * tau H + (k - 1) * t := by rw [hiso, Nat.mul_add]
  have e2 : k * maxTau (m - 1) = (k - 1) * maxTau (m - 1) + maxTau (m - 1) := by
    conv_lhs => rw [hk']
    rw [Nat.add_mul, one_mul]
  have e3 : (k - 1) * tau H ≤ (k - 1) * maxTau (m - 1) := Nat.mul_le_mul_left _ hH_le
  refine ⟨by omega, fun hb hn => ?_⟩
  have hpos : 0 < ((trees H).filter fun T => ∀ g ∈ F, g ∉ T).card := by
    have hs := spans_ne_of_biconnected hb hn (hG e₀)
    have : Nonempty V := hb.1.1
    obtain ⟨y, z, hyz⟩ : ∃ p q, G e₀ = s(p, q) := ⟨_, _, (Quot.out_eq (G e₀)).symm⟩
    have hsH : Spans H {e | H e ≠ G e₀} := by
      intro c hc
      refine hs c fun e he a b hab => ?_
      have hne : e ≠ e₀ := fun h => he (by rw [h])
      exact hc ⟨e, hne⟩ he a b hab
    have hex : ∃ T : Finset {e : E // e ≠ e₀}, IsTree H T ∧ ↑T ⊆ {e | H e ≠ G e₀} := by
      have hne : ∃ d : {e : E // e ≠ e₀}, H d ≠ G e₀ := by
        by_contra hall
        push Not at hall
        have h1 : Nat.card V ≤ 1 := by
          have : Subsingleton V := ⟨fun a b => by
            exact ((hsH (fun v => v = a) fun e he => absurd (hall e) he) a b rfl).symm⟩
          exact Finite.card_le_one_iff_subsingleton.2 this
        omega
      obtain ⟨d, hd⟩ := hne
      obtain ⟨T, hT, hsub, _⟩ := exists_isTree_mem hsH (e := d) hd (hG d.1)
      exact ⟨T, hT, hsub⟩
    obtain ⟨T, hT, hsub⟩ := hex
    refine Finset.card_pos.2 ⟨T, Finset.mem_filter.2 ⟨mem_trees.2 hT, fun g hg hgT => ?_⟩⟩
    exact hsub (Finset.mem_coe.2 hgT) (Finset.mem_filter.1 hg).2
  omega

/-- **Multiplicity.** If `G` is biconnected with `n ≥ 3` vertices and `e₀, e₁, e₂` are three copies
of the pair `uv`, removing `e₀` and subdividing `e₁` gives `G'` with as many edges and
`τ(G') > τ(G)`. With a fourth copy `G'` still has a multiple edge. -/
theorem multiplicity_improve [Finite V] [Fintype E] [DecidableEq E] {G : E → Sym2 V}
    (hG : Loopless G) (hb : Biconnected G) (hn : 3 ≤ Nat.card V) {e₀ e₁ e₂ : E} {u v : V}
    (h0 : G e₀ = s(u, v)) (h1 : G e₁ = s(u, v)) (h2 : G e₂ = s(u, v)) (h01 : e₁ ≠ e₀)
    (h02 : e₂ ≠ e₀) (h12 : e₁ ≠ e₂) :
    let G' := subdiv (fun e : {e : E // e ≠ e₀} => G e.1) ⟨e₁, h01⟩ u v
    Loopless G' ∧ Fintype.card (Option {e : E // e ≠ e₀}) = Fintype.card E ∧
      Nat.card (Option V) = Nat.card V + 1 ∧ tau G < tau G' ∧
      ((∃ e₃ : E, G e₃ = s(u, v) ∧ e₃ ≠ e₀ ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂) →
        ¬ Function.Injective G') := by
  classical
  intro G'
  set H : {e : E // e ≠ e₀} → Sym2 V := fun e => G e.1 with hH
  set f : {e : E // e ≠ e₀} := ⟨e₁, h01⟩ with hfdef
  set g : {e : E // e ≠ e₀} := ⟨e₂, h02⟩ with hgdef
  have hHf : H f = s(u, v) := h1
  have hHg : H g = s(u, v) := h2
  refine ⟨Loopless.subdiv (fun e : {e : E // e ≠ e₀} => hG e.1) _ _ _, Fintype.card_congr (Equiv.optionSubtypeNe e₀),
    Finite.card_option, ?_, ?_⟩
  swap
  · rintro ⟨e₃, h3, h30, h31, h32⟩ hinj
    have hne : ∀ (d : {e : E // e ≠ e₀}), d ≠ f → G' (some d) = (H d).map some := by
      intro d hd
      exact ite_eq_right hd
    have a : G' (some g) = G' (some ⟨e₃, h30⟩) := by
      rw [hne g (fun h => h12 (congrArg Subtype.val h).symm),
        hne ⟨e₃, h30⟩ (fun h => h31 (congrArg Subtype.val h)), hHg]
      exact congrArg _ h3.symm
    exact h32 (congrArg Subtype.val (Option.some.inj (hinj a))).symm
  have hiso : tau G = tau (addCopy H f) := by
    refine tau_congr (Equiv.refl V) (Equiv.optionSubtypeNe e₀) fun o => ?_
    rcases o with _ | e
    · have : G e₀ = H f := h0.trans hHf.symm
      simpa [addCopy] using this
    · simp [addCopy, hH]
  rw [tau_addCopy] at hiso
  have hsd : tau G' + ((trees H).filter (f ∈ ·)).card = 2 * tau H := tau_subdiv hHf
  set t := ((trees H).filter (f ∈ ·)).card with ht
  have hcm := card_mul_le (G := H) {f, g} f (fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · rfl
    · rw [Finset.mem_singleton.1 hd, hHg, hHf])
  have hfg : f ≠ g := fun h => h12 (congrArg Subtype.val h)
  rw [Finset.card_pair hfg, ← ht] at hcm
  have hpos : 0 < ((trees H).filter fun T => ∀ d ∈ ({f, g} : Finset _), d ∉ T).card := by
    have hs := spans_ne_of_biconnected hb hn (hG e₀)
    have : Nonempty V := hb.1.1
    have hsH : Spans H {e | H e ≠ G e₀} := by
      intro c hc
      refine hs c fun e he a b hab => ?_
      have hne : e ≠ e₀ := fun h => he (by rw [h])
      exact hc ⟨e, hne⟩ he a b hab
    have hne : ∃ d : {e : E // e ≠ e₀}, H d ≠ G e₀ := by
      by_contra hall
      push Not at hall
      have h1 : Nat.card V ≤ 1 := by
        have : Subsingleton V := ⟨fun a b => by
          exact ((hsH (fun v => v = a) fun e he => absurd (hall e) he) a b rfl).symm⟩
        exact Finite.card_le_one_iff_subsingleton.2 this
      omega
    obtain ⟨d, hd⟩ := hne
    obtain ⟨T, hT, hsub, _⟩ := exists_isTree_mem hsH (e := d) hd (hG d.1)
    refine Finset.card_pos.2 ⟨T, Finset.mem_filter.2 ⟨mem_trees.2 hT, fun x hx hxT => ?_⟩⟩
    refine hsub (Finset.mem_coe.2 hxT) ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hHf.trans h0.symm
    · rw [Finset.mem_singleton.1 hx]; exact hHg.trans h0.symm
  omega

/-! ### A vertex of degree two -/

/-- Spanning trees of a multigraph with one more edge that do not use it. -/
theorem card_filter_none_notMem [Fintype E] [DecidableEq E] (K : Option E → Sym2 V) :
    ((trees K).filter (none ∉ ·)).card = tau fun e => K (some e) := by
  have key : ∀ T : Finset E, IsTree K (T.map .some) ↔ IsTree (fun e => K (some e)) T := by
    intro T
    unfold IsTree
    rw [Finset.card_map]
    refine and_congr_right fun _ => forall_congr' fun c => imp_congr_left ?_
    constructor
    · intro h e he a b hab
      exact h (some e) (Finset.mem_coe.2 (Finset.mem_map_of_mem _ he)) a b hab
    · intro h o ho a b hab
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ho)
      exact h e he a b hab
  have : (trees K).filter (none ∉ ·) =
      (trees fun e => K (some e)).map (Finset.mapEmbedding .some).toEmbedding := by
    ext T'
    simp only [Finset.mem_filter, mem_trees, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨hT, hn⟩
      have : T'.eraseNone.map .some = T' := by
        rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
      exact ⟨T'.eraseNone, (key _).1 (by rwa [this]), this⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨(key T).2 hT, by simp⟩
  rw [this, Finset.card_map, tau]

/-- **Degree two.** A biconnected multigraph with `n ≥ 3` vertices, `m` edges and a vertex `x` of
degree two has at most `T(m - 1) + T(m - 2)` spanning trees. -/
theorem tau_le_of_degree_two [Finite V] [Fintype E] [DecidableEq E] {G : E → Sym2 V}
    (hG : Loopless G) (hb : Biconnected G) (hn : 3 ≤ Nat.card V) {x : V} {e₁ e₂ : E}
    (h12 : e₁ ≠ e₂) (hx : ∀ e, x ∈ G e ↔ e = e₁ ∨ e = e₂) {m : ℕ} (hm : Fintype.card E = m) :
    tau G ≤ maxTau (m - 1) + maxTau (m - 2) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 ((hx e₁).2 (Or.inl rfl))
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 ((hx e₂).2 (Or.inr rfl))
  have hux : u ≠ x := fun h => hG e₁ (by rw [hu, h]; rfl)
  have hwx : w ≠ x := fun h => hG e₂ (by rw [hw, h]; rfl)
  have huw : u ≠ w := by
    intro huw
    obtain ⟨z, hz⟩ : ∃ z : V, z ∉ ({x, u} : Finset V) := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (fun z (_ : z ∈ Finset.univ) => hall z)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Finset.card_pair hux.symm] at this
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    refine hz.1 (hb.2 u (fun v => v = x) (fun e a b hab ha hb' => ?_) x z hux.symm hz.2 rfl)
    have hxe : x ∉ G e := by
      intro h
      rcases (hx e).1 h with rfl | rfl
      · rw [hu, Sym2.eq_iff] at hab
        rcases hab with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hb' h2.symm
        · exact ha h2.symm
      · rw [hw, ← huw, Sym2.eq_iff] at hab
        rcases hab with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hb' h2.symm
        · exact ha h2.symm
    rw [hab] at hxe
    exact iff_of_false (fun h => hxe (h ▸ Sym2.mem_mk_left _ _))
      (fun h => hxe (h ▸ Sym2.mem_mk_right _ _))
  -- the graph `H = G - x` and `K = H + uw`
  have hmem : ∀ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, ∀ a ∈ G e.1, a ≠ x := by
    rintro ⟨e, h1, h2⟩ a ha rfl
    rcases (hx e).1 ha with h | h
    · exact h1 h
    · exact h2 h
  set H : {e : E // e ≠ e₁ ∧ e ≠ e₂} → Sym2 {y : V // y ≠ x} :=
    fun e => (G e.1).attachWith (hmem e) with hH
  set u' : {y : V // y ≠ x} := ⟨u, hux⟩ with hu'
  set w' : {y : V // y ≠ x} := ⟨w, hwx⟩ with hw'
  set K : Option {e : E // e ≠ e₁ ∧ e ≠ e₂} → Sym2 {y : V // y ≠ x} :=
    fun o => o.elim s(u', w') H with hK
  have val : ∀ e, (H e).map Subtype.val = G e.1 := fun e => Sym2.attachWith_map_subtypeVal _
  have lH : Loopless H := fun e h => hG e.1 (by
    rw [← val e]; exact (Sym2.isDiag_map Subtype.val_injective).2 h)
  have lK : Loopless K := by
    rintro (_ | e)
    · exact fun h => huw (congrArg Subtype.val (show u' = w' from h))
    · exact lH e
  have hcardE0 : Fintype.card {e : E // e ≠ e₁ ∧ e ≠ e₂} + 2 = m := by
    have : (Finset.univ.filter fun e => e ≠ e₁ ∧ e ≠ e₂) = (Finset.univ.erase e₁).erase e₂ := by
      ext e; simp [and_comm]
    rw [Fintype.card_subtype, this, Finset.card_erase_of_mem (by simp [h12.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm]
    have : 1 < Fintype.card E := Fintype.one_lt_card_iff.2 ⟨e₁, e₂, h12⟩
    omega
  -- `G` is `K` with the new edge subdivided
  set σ : Option {y : V // y ≠ x} ≃ V := Equiv.optionSubtypeNe x with hσ
  set φ : Option (Option {e : E // e ≠ e₁ ∧ e ≠ e₂}) → E :=
    fun o => o.elim e₂ (fun p => p.elim e₁ Subtype.val) with hφ
  have φ_bij : Function.Bijective φ := by
    constructor
    · rintro (_ | _ | a) (_ | _ | b) h
      all_goals simp only [hφ, Option.elim] at h
      · rfl
      · exact absurd h h12.symm
      · exact absurd h.symm b.2.2
      · exact absurd h h12
      · rfl
      · exact absurd h.symm b.2.1
      · exact absurd h a.2.2
      · exact absurd h a.2.1
      · rw [Subtype.ext h]
    · intro e
      by_cases h1 : e = e₁
      · exact ⟨some none, h1.symm⟩
      by_cases h2 : e = e₂
      · exact ⟨none, h2.symm⟩
      exact ⟨some (some ⟨e, h1, h2⟩), rfl⟩
  have hiso : tau G = tau (subdiv K none u' w') := by
    refine tau_congr σ (Equiv.ofBijective φ φ_bij) fun o => ?_
    rcases o with _ | _ | e
    · show G e₂ = (s(none, some w') : Sym2 (Option {y : V // y ≠ x})).map σ
      rw [hw]; rfl
    · show G e₁ = (s(some u', none) : Sym2 (Option {y : V // y ≠ x})).map σ
      rw [hu]; exact Sym2.eq_swap
    · show G e.1 = ((H e).map some).map σ
      rw [Sym2.map_map]
      exact (val e).symm
  have hsd := tau_subdiv (G := K) (e₀ := none) (u := u') (v := w') rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := trees K) (none ∈ ·)
  have hH' : ((trees K).filter (none ∉ ·)).card = tau H := card_filter_none_notMem K
  have hKle : tau K ≤ maxTau (m - 1) :=
    tau_le_maxTau lK (by rw [Fintype.card_option]; omega)
  have hHle : tau H ≤ maxTau (m - 2) := tau_le_maxTau lH (by omega)
  change _ = tau K at hsplit
  omega

/-! ### Extremizers have no triple edges -/

theorem lt_maxTau_of_four_le {m : ℕ} (hm : 4 ≤ m) : m < maxTau m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h2 : 1 < maxTau 2 := by
      have := maxTau_lt_succ (le_refl 1)
      rwa [maxTau_one] at this
    have h := maxTau_mul_lt (a := 2) (b := 2) (by omega) (by omega)
    have := Nat.mul_le_mul (Nat.succ_le_of_lt h2) (Nat.succ_le_of_lt h2)
    norm_num at h this ⊢
    omega
  | succ n hn ih =>
    have := maxTau_lt_succ (m := n) (by omega)
    omega

/-- An extremizer of `T(m)`, `m ≥ 4`, has no three parallel copies. -/
theorem no_triple_edge_of_extremal [Finite V] [Fintype E] {G : E → Sym2 V} (hG : Loopless G)
    (hc : Conn G) {m : ℕ} (hm : Fintype.card E = m) (hm4 : 4 ≤ m) (hext : tau G = maxTau m)
    {e₀ e₁ e₂ : E} (h01 : e₁ ≠ e₀) (h02 : e₂ ≠ e₀) (h12 : e₁ ≠ e₂) (h1 : G e₁ = G e₀) :
    G e₂ ≠ G e₀ := by
  classical
  intro h2
  have hb : Biconnected G := ⟨hc, fun x => by
    by_contra hx
    have := (tau_lt_maxTau_of_cutVertex hG hc hx hm).2
    omega⟩
  have hn : 3 ≤ Nat.card V := by
    by_contra hn
    have hle := tau_le_choose G
    have hlt := lt_maxTau_of_four_le hm4
    have : Nat.card V - 1 = 0 ∨ Nat.card V - 1 = 1 := by omega
    rcases this with h | h <;> rw [h, hm] at hle
    · rw [Nat.choose_zero_right] at hle; omega
    · rw [Nat.choose_one_right] at hle; omega
  obtain ⟨u, v, huv⟩ : ∃ p q, G e₀ = s(p, q) := ⟨_, _, (Quot.out_eq (G e₀)).symm⟩
  obtain ⟨hl, hcard, _, hlt, _⟩ := multiplicity_improve hG hb hn huv (h1.trans huv)
    (h2.trans huv) h01 h02 h12
  have := tau_le_maxTau hl (hcard.trans hm)
  omega

/-! ### A cut vertex: a better multigraph in the same class -/

/-- Relabel a finite multigraph with `m` edges on `Fin n` and `Fin m`. -/
theorem exists_fin_copy {V' E' : Type*} [Finite V'] [Fintype E'] {G : E' → Sym2 V'} {m : ℕ}
    (hm : Fintype.card E' = m) :
    ∃ n : ℕ, ∃ G' : Fin m → Sym2 (Fin n), (Loopless G → Loopless G') ∧
      (Function.Injective G' ↔ Function.Injective G) ∧ tau G' = tau G := by
  classical
  have := Fintype.ofFinite V'
  have ε : E' ≃ Fin m := Fintype.equivFinOfCardEq hm
  set σ := Fintype.equivFin V'
  set G' : Fin m → Sym2 (Fin (Fintype.card V')) := fun i => (G (ε.symm i)).map σ with hG'
  refine ⟨_, G', fun h i hi => ?_, ?_, tau_congr σ ε fun e => by simp [hG']⟩
  · exact h (ε.symm i) ((Sym2.isDiag_map σ.injective).1 hi)
  · rw [hG', show (fun i => (G (ε.symm i)).map σ) = Sym2.map σ ∘ G ∘ ε.symm from rfl,
      (Sym2.map.injective σ.injective).of_comp_iff]
    exact ε.symm.injective_comp G

theorem subdiv_injective [DecidableEq E] {G : E → Sym2 V} {e₀ : E} {u v : V}
    (huv : u ≠ v) (hinj : Set.InjOn G {e | e ≠ e₀}) :
    Function.Injective (subdiv G e₀ u v) := by
  have hmap : ∀ d, d ≠ e₀ → subdiv G e₀ u v (some d) = (G d).map some := fun d hd =>
    ite_eq_right hd
  have h0 : subdiv G e₀ u v (some e₀) = s(some u, none) := ite_eq_left rfl
  have hn : ∀ d, d ≠ e₀ → none ∉ subdiv G e₀ u v (some d) := by
    intro d hd h
    rw [hmap d hd] at h
    obtain ⟨a, _, ha⟩ := Sym2.mem_map.1 h
    exact Option.some_ne_none a ha
  have hne : s(some u, none) ≠ (s(none, some v) : Sym2 (Option V)) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Option.some_ne_none u h1
    · exact huv (Option.some.inj h1)
  have hnone : ∀ d : E, subdiv G e₀ u v (some d) ≠ subdiv G e₀ u v none := by
    intro d h
    by_cases hd : d = e₀
    · rw [hd, h0] at h
      exact hne h
    · exact hn d hd (h ▸ Sym2.mem_mk_left _ _)
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm (hnone b)
  · exact absurd h (hnone a)
  · by_cases ha : a = e₀
    · by_cases hb : b = e₀
      · rw [ha, hb]
      · refine absurd ?_ (hn b hb)
        rw [← h, ha, h0]
        exact Sym2.mem_mk_right _ _
    · by_cases hb : b = e₀
      · refine absurd ?_ (hn a ha)
        rw [h, hb, h0]
        exact Sym2.mem_mk_right _ _
      · rw [hmap a ha, hmap b hb] at h
        rw [hinj ha hb (Sym2.map.injective (Option.some_injective V) h)]

/-- For every `m ≥ 3` there is a simple graph with `m` edges and at least two spanning trees. -/
theorem exists_simple_two_le_tau {m : ℕ} (hm : 3 ≤ m) :
    ∃ n : ℕ, ∃ G : Fin m → Sym2 (Fin n), Loopless G ∧ Function.Injective G ∧ 2 ≤ tau G := by
  induction m, hm using Nat.le_induction with
  | base =>
    set D : Fin 2 → Sym2 (Fin 2) := fun _ => s(0, 1) with hD
    have lD : Loopless D := fun _ h => by simp [hD] at h
    have tD : ∀ i : Fin 2, IsTree D {i} := by
      intro i
      refine ⟨by simp, fun c hc x y hx => ?_⟩
      have h01 := hc i (by simp) 0 1 rfl
      have : ∀ z : Fin 2, c z ↔ c 0 := fun z => by
        match z with
        | 0 => exact Iff.rfl
        | 1 => exact h01.symm
      exact (this y).2 ((this x).1 hx)
    have h2 : 1 < tau D := Finset.one_lt_card.2
      ⟨{0}, mem_trees.2 (tD 0), {1}, mem_trees.2 (tD 1), by decide⟩
    have hsd := tau_subdiv (G := D) (e₀ := 0) (u := 0) (v := 1) rfl
    have hsub : ((trees D).filter ((0 : Fin 2) ∈ ·)).card ≤ tau D := Finset.card_filter_le _ _
    have hinj : Function.Injective (subdiv D 0 0 1) :=
      subdiv_injective (by decide) fun a ha b hb _ => by
        simp only [Set.mem_ofPred_eq] at ha hb
        omega
    obtain ⟨n, G', hl, hi, ht⟩ := exists_fin_copy (G := subdiv D 0 0 1) (m := 3) (by simp)
    exact ⟨n, G', hl (lD.subdiv _ _ _), hi.2 hinj, by omega⟩
  | succ m hm ih =>
    classical
    obtain ⟨n, G, hl, hi, ht⟩ := ih
    have e : Fin m := ⟨0, by omega⟩
    obtain ⟨u, v, huv⟩ : ∃ p q, G e = s(p, q) := ⟨_, _, (Quot.out_eq (G e)).symm⟩
    have hne : u ≠ v := fun h => hl e (by rw [huv]; exact h)
    have hsd := tau_subdiv huv
    have hsub : ((trees G).filter (e ∈ ·)).card ≤ tau G := Finset.card_filter_le _ _
    obtain ⟨n', G', hl', hi', ht'⟩ := exists_fin_copy (G := subdiv G e u v) (m := m + 1) (by simp)
    exact ⟨n', G', hl' (hl.subdiv _ _ _), hi'.2 (subdiv_injective hne hi.injOn), by omega⟩

/-- Contracting an edge that lies in every spanning tree. -/
theorem contract_bridge [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : E → Sym2 V} (hG : Loopless G) (hc : Conn G) {b : E} {p q : V} (hpq : p ≠ q)
    (hb : G b = s(p, q)) (hall : ∀ T, IsTree G T → b ∈ T) :
    tau (contract G b hpq) = tau G ∧ Loopless (contract G b hpq) ∧
      (Function.Injective G → Function.Injective (contract G b hpq)) := by
  have ht : tau (contract G b hpq) = tau G := by
    rw [tau_contract hpq hb, Finset.filter_true_of_mem fun T hT => hall T (mem_trees.1 hT), tau]
  have hm : ∀ z z' : V, merge hpq z = merge hpq z' →
      z = z' ∨ ((z = p ∨ z = q) ∧ (z' = p ∨ z' = q)) := by
    intro z z' h
    have h' := congrArg Subtype.val h
    unfold merge at h'
    split_ifs at h' with h1 h2 h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr ⟨Or.inr h1, Or.inl h'.symm⟩
    · exact Or.inr ⟨Or.inl h', Or.inr h2⟩
    · exact Or.inl h'
  refine ⟨ht, fun e hd => ?_, fun hinj e e' h => ?_⟩
  · -- a loop after contraction would be a copy parallel to `b`
    obtain ⟨x, y, hxy⟩ : ∃ x y, G e.1 = s(x, y) := ⟨_, _, (Quot.out_eq (G e.1)).symm⟩
    have hne : x ≠ y := fun h => hG e.1 (by rw [hxy]; exact h)
    unfold contract at hd
    rw [hxy, Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
    have hpar : G e.1 = G b := by
      rcases hm x y hd with h | ⟨hx, hy⟩
      · exact absurd h hne
      rw [hxy, hb]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    obtain ⟨T, hT, hbT⟩ := exists_isTree_of_conn hG hc b
    have heT : e.1 ∉ T := fun h => e.2 (hT.injOn (Finset.mem_coe.2 h) (Finset.mem_coe.2 hbT) hpar)
    have h2 := hall _ ((isTree_map_swap hpar T).2 hT)
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at h2
    exact heT h2
  · by_contra hee
    have hee' : e.1 ≠ e'.1 := fun h' => hee (Subtype.ext h')
    obtain ⟨x, y, hxy⟩ : ∃ x y, G e.1 = s(x, y) := ⟨_, _, (Quot.out_eq (G e.1)).symm⟩
    obtain ⟨x', y', hxy'⟩ : ∃ x y, G e'.1 = s(x, y) := ⟨_, _, (Quot.out_eq (G e'.1)).symm⟩
    have hne : x ≠ y := fun h => hG e.1 (by rw [hxy]; exact h)
    have hsp : Spans G {d | d ≠ b} := by
      intro c hcr
      have h1 : c x ↔ c y := hcr e.1 e.2 x y hxy
      have h2 : c x' ↔ c y' := hcr e'.1 e'.2 x' y' hxy'
      have key : c p ↔ c q := by
        have hpqc : ∀ z z', (z = p ∨ z = q) → (z' = p ∨ z' = q) → z ≠ z' → (c z ↔ c z') →
            (c p ↔ c q) := by
          rintro z z' (rfl | rfl) (rfl | rfl) hz h
          · exact absurd rfl hz
          · exact h
          · exact h.symm
          · exact absurd rfl hz
        have aux : ∀ a a₂ d d₂ : V, a ≠ d → (c a ↔ c d) → (c a₂ ↔ c d₂) →
            merge hpq a = merge hpq a₂ → merge hpq d = merge hpq d₂ →
            s(a, d) ≠ s(a₂, d₂) → (c p ↔ c q) := by
          intro a a₂ d d₂ had i1 i2 m1 m2 hs
          rcases hm a a₂ m1 with h3 | ⟨ha, ha₂⟩ <;> rcases hm d d₂ m2 with h4 | ⟨hd, hd₂⟩
          · exact absurd (by rw [h3, h4]) hs
          · have hdd : d ≠ d₂ := fun h => hs (by rw [h3, h])
            exact hpqc d d₂ hd hd₂ hdd (i1.symm.trans (h3 ▸ i2))
          · have haa : a ≠ a₂ := fun h => hs (by rw [h4, h])
            exact hpqc a a₂ ha ha₂ haa (i1.trans (h4 ▸ i2.symm))
          · exact hpqc a d ha hd had i1
        have hs : s(x, y) ≠ s(x', y') := fun h' => hee' (hinj (by rw [hxy, hxy', h']))
        unfold contract at h
        rw [hxy, hxy', Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · exact aux x x' y y' hne h1 h2 m1 m2 hs
        · exact aux x y' y x' hne h1 h2.symm m1 m2 (by rwa [Sym2.eq_swap (a := y')])
      refine hc.2 c fun d _ a a' hab => ?_
      by_cases hd : d = b
      · rw [hd, hb, Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · exact key.symm
      · exact hcr d hd a a' hab
    obtain ⟨T, hT, hsub, _⟩ := exists_isTree_mem hsp (e := e.1) e.2 (hG e.1)
    exact hsub (Finset.mem_coe.2 (hall T hT)) rfl

/-- Moving an end of an edge across the cut vertex, when no edge is a bridge. The edge `g₀` is left
in place, together with its parallel copies. -/
theorem exists_move_improvement [Finite V] [Fintype E] [DecidableEq E] {G : E → Sym2 V}
    (hG : Loopless G) (hc : Conn G) {x : V} (hx : ¬ SpansAvoiding G x) (g₀ : E)
    (hnb : ∀ e, ∃ T, IsTree G T ∧ e ∉ T) {m : ℕ} (hm : Fintype.card E = m) :
    ∃ n : ℕ, ∃ G' : Fin m → Sym2 (Fin n), Loopless G' ∧ tau G < tau G' ∧
      (Function.Injective G → Function.Injective G') ∧
      ((∃ h, h ≠ g₀ ∧ G h = G g₀) → ¬ Function.Injective G') := by
  classical
  obtain ⟨V₁, V₂, E₁, E₂, _, _, _, _, _, G₁, G₂, v₁, v₂, σ, ε, l1, l2, c1, c2, n1, n2, hmap,
    d₂, hd₂⟩ := exists_glue_of_not_spansAvoiding hG hc hx g₀
  -- an edge at the cut vertex on each side
  obtain ⟨e, u, hu⟩ : ∃ e u, G₁ e = s(v₁, u) := by
    by_contra h
    push Not at h
    obtain ⟨e⟩ := n1
    obtain ⟨a, b, hab⟩ : ∃ a b, G₁ e = s(a, b) := ⟨_, _, (Quot.out_eq (G₁ e)).symm⟩
    have hv : ∀ d, v₁ ∉ G₁ d := fun d hd => by
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hd
      exact h d z hz
    have key : ∀ z, z = v₁ := fun z => ((c1.2 (fun y => y = v₁) (fun d _ p q hpq => by
      have hp : p ≠ v₁ := fun h' => hv d (by rw [hpq, h']; exact Sym2.mem_mk_left _ _)
      have hq : q ≠ v₁ := fun h' => hv d (by rw [hpq, h']; exact Sym2.mem_mk_right _ _)
      exact iff_of_false hp hq) v₁ z rfl))
    exact l1 e (by rw [hab, Sym2.mk_isDiag_iff, key a, key b])
  obtain ⟨f, w, hf⟩ : ∃ f w, G₂ f = s(v₂, w) := by
    by_contra h
    push Not at h
    obtain ⟨f⟩ := n2
    obtain ⟨a, b, hab⟩ : ∃ a b, G₂ f = s(a, b) := ⟨_, _, (Quot.out_eq (G₂ f)).symm⟩
    have hv : ∀ d, v₂ ∉ G₂ d := fun d hd => by
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hd
      exact h d z hz
    have key : ∀ z, z = v₂ := fun z => ((c2.2 (fun y => y = v₂) (fun d _ p q hpq => by
      have hp : p ≠ v₂ := fun h' => hv d (by rw [hpq, h']; exact Sym2.mem_mk_left _ _)
      have hq : q ≠ v₂ := fun h' => hv d (by rw [hpq, h']; exact Sym2.mem_mk_right _ _)
      exact iff_of_false hp hq) v₂ z rfl))
    exact l2 f (by rw [hab, Sym2.mk_isDiag_iff, key a, key b])
  have hvu : v₁ ≠ u := fun h => l1 e (by rw [hu]; exact h)
  have hw : v₂ ≠ w := fun h => l2 f (by rw [hf]; exact h)
  have ht : tau G = tau (glue G₁ G₂ v₁ v₂) := tau_congr σ ε hmap
  -- a tree of the first side avoiding `e`
  obtain ⟨T, hT, heT⟩ := hnb (ε (.inl e))
  have hTg : IsTree (glue G₁ G₂ v₁ v₂) (T.map ε.symm.toEmbedding) := by
    have h := isTree_congr σ ε hmap (T.map ε.symm.toEmbedding)
    refine h.1 ?_
    rwa [Finset.map_map, show ε.symm.toEmbedding.trans ε.toEmbedding = Function.Embedding.refl _
      from Function.Embedding.ext fun a => ε.apply_symm_apply a, Finset.map_refl]
  rw [← Finset.toLeft_disjSum_toRight (u := T.map ε.symm.toEmbedding), isTree_glue] at hTg
  have he0 : e ∉ (T.map ε.symm.toEmbedding).toLeft := by
    rw [Finset.mem_toLeft, Finset.mem_map_equiv, Equiv.symm_symm]
    exact heT
  obtain ⟨T₂, hT₂, hfT⟩ := exists_isTree_of_conn l2 c2 f
  have hlt := tau_glue_lt_tau_move hu hf hTg.1 he0 hT₂ hfT
  set G'' := move G₁ G₂ v₁ v₂ e u w with hG''
  have hcard : Fintype.card (E₁ ⊕ E₂) = m := (Fintype.card_congr ε).trans hm
  obtain ⟨n, G', hl, hi, htt⟩ := exists_fin_copy (G := G'') hcard
  have hinr : ∀ d, G'' (.inr d) = glue G₁ G₂ v₁ v₂ (.inr d) := fun d =>
    Function.update_of_ne (by simp) _ _
  refine ⟨n, G', hl (l1.move l2 hw), by omega, fun hinj => hi.2 ?_, fun ⟨h, hne, hpar⟩ hinj => ?_⟩
  · have hglue : Function.Injective (glue G₁ G₂ v₁ v₂) := by
      intro a b hab
      exact ε.injective (hinj (by rw [hmap, hmap, hab]))
    intro a b hab
    have hnew : ∀ d, d ≠ .inl e → G'' d ≠ G'' (.inl e) := by
      intro d hd h
      rw [show G'' d = glue G₁ G₂ v₁ v₂ d from Function.update_of_ne hd _ _,
        show G'' (.inl e) = s(.inl u, inr₂ v₁ v₂ w) from Function.update_self _ _ _,
        show inr₂ v₁ v₂ w = .inr ⟨w, hw.symm⟩ from dite_eq_right hw.symm] at h
      rcases d with d | d
      · have h1 : (.inr ⟨w, hw.symm⟩ : V₁ ⊕ {z : V₂ // z ≠ v₂}) ∈ (G₁ d).map .inl := by
          rw [show (G₁ d).map Sum.inl = glue G₁ G₂ v₁ v₂ (.inl d) from rfl, h]
          exact Sym2.mem_mk_right _ _
        obtain ⟨_, _, h2⟩ := Sym2.mem_map.1 h1
        exact Sum.inl_ne_inr h2
      · have h1 : (.inl u : V₁ ⊕ {z : V₂ // z ≠ v₂}) ∈ (G₂ d).map (inr₂ v₁ v₂) := by
          rw [show (G₂ d).map (inr₂ v₁ v₂) = glue G₁ G₂ v₁ v₂ (.inr d) from rfl, h]
          exact Sym2.mem_mk_left _ _
        obtain ⟨z, _, h2⟩ := Sym2.mem_map.1 h1
        unfold inr₂ at h2
        split_ifs at h2
        exact hvu (Sum.inl.inj h2)
    by_cases ha : a = .inl e
    · by_cases hb : b = .inl e
      · rw [ha, hb]
      · exact absurd (hab.symm.trans (by rw [ha])) (hnew b hb)
    · by_cases hb : b = .inl e
      · exact absurd (hab.trans (by rw [hb])) (hnew a ha)
      · refine hglue ?_
        rwa [show G'' a = glue G₁ G₂ v₁ v₂ a from Function.update_of_ne ha _ _,
          show G'' b = glue G₁ G₂ v₁ v₂ b from Function.update_of_ne hb _ _] at hab
  · -- the parallel copy of `g₀` lies on the same side
    obtain ⟨d, rfl⟩ := ε.surjective h
    rw [← hd₂, hmap, hmap] at hpar
    have hpar' := Sym2.map.injective σ.injective hpar
    rcases d with d | d
    · obtain ⟨a, b, hab⟩ : ∃ a b, G₂ d₂ = s(a, b) := ⟨_, _, (Quot.out_eq (G₂ d₂)).symm⟩
      have hz : ∀ z ∈ G₂ d₂, z = v₂ := by
        intro z hz
        have h1 : inr₂ v₁ v₂ z ∈ (G₁ d).map Sum.inl := by
          rw [show (G₁ d).map Sum.inl = glue G₁ G₂ v₁ v₂ (.inl d) from rfl, hpar']
          exact Sym2.mem_map.2 ⟨z, hz, rfl⟩
        obtain ⟨_, _, h2⟩ := Sym2.mem_map.1 h1
        by_contra hzv
        rw [show inr₂ v₁ v₂ z = .inr ⟨z, hzv⟩ from dite_eq_right hzv] at h2
        exact Sum.inl_ne_inr h2
      exact l2 d₂ (by
        rw [hab, Sym2.mk_isDiag_iff, hz a (hab ▸ Sym2.mem_mk_left _ _),
          hz b (hab ▸ Sym2.mem_mk_right _ _)])
    · have hdd : d ≠ d₂ := fun h' => hne (by rw [h', hd₂])
      have : ¬ Function.Injective G'' := fun h' =>
        hdd (Sum.inr.inj (h' (by rw [hinr, hinr, hpar'])))
      exact this (hi.1 hinj)

/-- **Cut vertex, simple graphs**: with `m ≥ 3` edges, a simple graph with a cut vertex is not
extremal among simple graphs. -/
theorem exists_simple_gt_of_cutVertex [Finite V] [Fintype E] {G : E → Sym2 V} (hG : Loopless G)
    (hs : Function.Injective G) (hc : Conn G) {x : V} (hx : ¬ SpansAvoiding G x) {m : ℕ}
    (hm : Fintype.card E = m) (hm3 : 3 ≤ m) :
    ∃ n : ℕ, ∃ G' : Fin m → Sym2 (Fin n),
      Loopless G' ∧ Function.Injective G' ∧ Conn G' ∧ tau G < tau G' := by
  classical
  have g₀ : E := Classical.choice (Fintype.card_pos_iff.1 (by omega))
  suffices h : ∃ n : ℕ, ∃ G' : Fin m → Sym2 (Fin n),
      Loopless G' ∧ Function.Injective G' ∧ tau G < tau G' by
    obtain ⟨n, G', h1, h2, h3⟩ := h
    exact ⟨n, G', h1, h2, conn_of_tau_pos (by omega), h3⟩
  by_cases hnb : ∀ e, ∃ T, IsTree G T ∧ e ∉ T
  · obtain ⟨n, G', hl, hlt, hi, _⟩ := exists_move_improvement hG hc hx g₀ hnb hm
    exact ⟨n, G', hl, hi hs, hlt⟩
  push Not at hnb
  obtain ⟨b, hb⟩ := hnb
  obtain ⟨p, q, hpq⟩ : ∃ p q, G b = s(p, q) := ⟨_, _, (Quot.out_eq (G b)).symm⟩
  have hne : p ≠ q := fun h => hG b (by rw [hpq]; exact h)
  obtain ⟨ht, hl, hi⟩ := contract_bridge hG hc hne hpq hb
  set H := contract G b hne with hH
  have hcard : Fintype.card {e : E // e ≠ b} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hm]
  have htau : 0 < tau G := by
    obtain ⟨T, hT, _⟩ := exists_isTree_of_conn hG hc g₀
    exact Finset.card_pos.2 ⟨T, mem_trees.2 hT⟩
  by_cases hH2 : 2 ≤ tau H
  · -- subdivide an edge of `H` that some tree avoids
    obtain ⟨T₁, h1, T₂, h2, h12⟩ := Finset.one_lt_card.1 hH2
    rw [mem_trees] at h1 h2
    obtain ⟨f, hf1, hf2⟩ : ∃ f ∈ T₁, f ∉ T₂ := by
      by_contra h
      push Not at h
      refine h12 (Finset.eq_of_subset_of_card_le h ?_)
      have := h1.1
      have := h2.1
      omega
    obtain ⟨u, v, huv⟩ : ∃ u v, H f = s(u, v) := ⟨_, _, (Quot.out_eq (H f)).symm⟩
    have huvne : u ≠ v := fun h => hl f (by rw [huv]; exact h)
    have hsd := tau_subdiv huv
    have hlt : ((trees H).filter (f ∈ ·)).card < tau H :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨T₂, mem_trees.2 h2, hf2⟩)
    obtain ⟨n, G', hl', hi', ht'⟩ := exists_fin_copy (G := subdiv H f u v) (m := m) (by
      rw [Fintype.card_option, hcard]; omega)
    exact ⟨n, G', hl' (hl.subdiv _ _ _), hi'.2 (subdiv_injective huvne (hi hs).injOn),
      by omega⟩
  · obtain ⟨n, G', hl', hi', ht'⟩ := exists_simple_two_le_tau hm3
    exact ⟨n, G', hl', hi', by omega⟩

/-- **Cut vertex, non-simple multigraphs**: a non-simple multigraph with a cut vertex is not
extremal among non-simple multigraphs. -/
theorem exists_nonsimple_gt_of_cutVertex [Finite V] [Fintype E] {G : E → Sym2 V}
    (hG : Loopless G) (hs : ¬ Function.Injective G) (hc : Conn G) {x : V}
    (hx : ¬ SpansAvoiding G x) {m : ℕ} (hm : Fintype.card E = m) :
    ∃ n : ℕ, ∃ G' : Fin m → Sym2 (Fin n),
      Loopless G' ∧ ¬ Function.Injective G' ∧ Conn G' ∧ tau G < tau G' := by
  classical
  have h2 := two_le_card_of_not_spansAvoiding hG hc hx
  suffices h : ∃ n : ℕ, ∃ G' : Fin m → Sym2 (Fin n),
      Loopless G' ∧ ¬ Function.Injective G' ∧ tau G < tau G' by
    obtain ⟨n, G', h1, h2, h3⟩ := h
    exact ⟨n, G', h1, h2, conn_of_tau_pos (by omega), h3⟩
  by_cases hnb : ∀ e, ∃ T, IsTree G T ∧ e ∉ T
  · obtain ⟨g, h, hgh, hne⟩ : ∃ g h, G g = G h ∧ g ≠ h := by
      simpa [Function.Injective] using hs
    obtain ⟨n, G', hl, hlt, _, hi⟩ := exists_move_improvement hG hc hx g hnb hm
    exact ⟨n, G', hl, hi ⟨h, hne.symm, hgh.symm⟩, hlt⟩
  push Not at hnb
  obtain ⟨b, hb⟩ := hnb
  obtain ⟨p, q, hpq⟩ : ∃ p q, G b = s(p, q) := ⟨_, _, (Quot.out_eq (G b)).symm⟩
  have hne : p ≠ q := fun h => hG b (by rw [hpq]; exact h)
  obtain ⟨ht, hl, _⟩ := contract_bridge hG hc hne hpq hb
  set H := contract G b hne with hH
  have hcard : Fintype.card {e : E // e ≠ b} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hm]
  obtain ⟨f⟩ : Nonempty {e : E // e ≠ b} := Fintype.card_pos_iff.1 (by omega)
  have htau : 0 < tau H := by
    obtain ⟨T, hT, _⟩ := exists_isTree_of_conn hG hc b
    rw [ht]
    exact Finset.card_pos.2 ⟨T, mem_trees.2 hT⟩
  have hpos := card_filter_mem_pos hl (conn_of_tau_pos htau) f
  have hadd := tau_addCopy H f
  obtain ⟨n, G', hl', hi', ht'⟩ := exists_fin_copy (G := addCopy H f) (m := m) (by
    rw [Fintype.card_option, hcard]; omega)
  refine ⟨n, G', hl' (hl.addCopy _), fun h => ?_, by omega⟩
  exact Option.some_ne_none f (hi'.1 h (show addCopy H f (some f) = addCopy H f none from rfl))

end Multitree
