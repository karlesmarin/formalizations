/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVLines
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Ducci IV. Characters on the image of coordinate subgroups

Take an additive map from a product of abelian groups to a finite abelian
p-group. Suppose the kernel is cyclic of p-power order and p is odd.
Given a finite family of subgroups supported on distinct coordinates, a
single complex character is nontrivial on every one of their nonzero
images. If every character vanishes on an active image (in multiplicative
notation, is identically one), some active subgroup maps to zero. Provided
the active subgroups are nontrivial, that subgroup is unique even among
all the nontrivial coordinate subgroups in the family.

This proves the group-theoretic implication in the lemma on prime-order
lines of Carles Marín's Paper IV. The identification of the arithmetic groups,
the counts by inclusion-exclusion and the translation to valuations are
separate steps. Active indices are defined for each given character.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The results and their scope are stated above.
-/

@[expose] public section

namespace DucciIVCharacters

open AddSubgroup Module
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {κ ι : Type*} {G : κ → Type*}
    [∀ j, AddCommGroup (G j)] {C : Type*} [AddCommGroup C]

/-- An element of prime power order has a coordinate of the same order. -/
theorem full_order_coordinate [Nonempty κ] (x : ∀ j, G j) {e : ℕ}
    (ho : addOrderOf x = p ^ e) : ∃ t, addOrderOf (x t) = addOrderOf x := by
  have hp := Fact.out (p := p.Prime)
  have he : p ^ e • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  have hd (t : κ) : addOrderOf (x t) ∣ p ^ e := by
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congrFun he t)
  by_contra! h
  have small : ∀ t, ∃ k < e, addOrderOf (x t) = p ^ k := by
    intro t
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).mp (hd t)
    refine ⟨k, lt_of_le_of_ne hk ?_, hk'⟩
    rintro rfl
    exact h t (hk'.trans ho.symm)
  obtain ⟨t⟩ := ‹Nonempty κ›
  obtain ⟨k, hk, _⟩ := small t
  have hz : p ^ (e-1) • x = 0 := by
    funext j
    rw [Pi.smul_apply, Pi.zero_apply, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    obtain ⟨l, hl, horder⟩ := small j
    rw [horder, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  rw [ho, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd
  omega

/-- One coordinate is faithful on the cyclic kernel. No finiteness of the ambient product is used. -/
theorem faithful_coordinate [Nonempty κ] (q : (∀ j, G j) →+ C) [IsAddCyclic q.ker]
    {e : ℕ} (hker : Nat.card q.ker = p ^ e) :
    ∃ t, ∀ y, q y = 0 → y t = 0 → y = 0 := by
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_generator (α := q.ker)
  have ord : addOrderOf (a : ∀ j, G j) = p ^ e := by
    rw [AddSubgroup.addOrderOf_coe, addOrderOf_eq_card_of_forall_mem_zmultiples ha, hker]
  obtain ⟨t, ht⟩ := full_order_coordinate a.val ord
  refine ⟨t, ?_⟩
  intro y hy yt
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha ⟨y, hy⟩)
  have hky : k • a.val = y := congrArg Subtype.val hk
  rw [← hky] at yt ⊢
  rw [Pi.smul_apply, ← addOrderOf_dvd_iff_zsmul_eq_zero, ht] at yt
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mp yt

omit [Fact p.Prime] in
/-- A nonzero image contains a nonzero p-torsion element with a lift in the same subgroup. -/
theorem lift_line {P : Type*} [AddCommGroup P] (q : P →+ C)
    (hC : ∀ z : C, ∃ n : ℕ, (p ^ n) • z = 0)
    (U : AddSubgroup P) (hu : ¬ U ≤ q.ker) :
    ∃ x ∈ U, q x ≠ 0 ∧ p • q x = 0 := by
  classical
  obtain ⟨y, hy, hn⟩ := Set.not_subset.mp (show ¬ (U : Set P) ⊆ q.ker from hu)
  have he := hC (q y)
  have hmin := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h, pow_zero, one_smul] at hmin
    exact (hn hmin).elim
  | succ k =>
    have hk : k < Nat.find he := by omega
    refine ⟨p ^ k • y, U.nsmul_mem hy _, ?_, ?_⟩
    · rw [map_nsmul]
      exact Nat.find_min he hk
    · rw [map_nsmul, ← mul_smul, ← pow_succ']
      rwa [h] at hmin

/-- An additive character of a subgroup extends to the finite abelian group. -/
theorem extend_character [Finite C] (H : AddSubgroup C) (φ : AddChar H ℂ) :
    ∃ χ : AddChar C ℂ, ∀ x : H, χ x.val = φ x := by
  let ψ : H.toSubgroup →* ℂˣ := φ.toMonoidHom.toHomUnits
  obtain ⟨ρ, hρ⟩ := MonoidHom.domRestrict_surjective ℂ H.toSubgroup ψ
  refine ⟨AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp ρ), ?_⟩
  intro x
  exact congrArg Units.val (DFunLike.congr_fun hρ (Multiplicative.ofAdd x))

attribute [local instance] AddSubgroup.torsionBy.zmodModule

/-- Scalar multiplication on the torsion subgroup is repeated addition in the ambient group. -/
theorem torsion_coeff (c : ZMod p) (x : C[p]) :
    (c • x : C[p]).val = c.val • x.val := by
  calc
    _ = ((c.val : ZMod p) • x : C[p]).val := by rw [ZMod.natCast_zmod_val]
    _ = _ := by rw [Nat.cast_smul_eq_nsmul]; rfl

/-- Discard the faithful coordinate. Vectors with the remaining supports project independently. -/
theorem independent_off [Fintype ι] (q : (∀ j, G j) →+ C) (t : κ)
    (ht : ∀ y, q y = 0 → y t = 0 → y = 0)
    (σ : ι ↪ κ) (hoff : ∀ i, σ i ≠ t)
    (x : ι → ∀ j, G j) (hs : ∀ i j, j ≠ σ i → x i j = 0)
    (v : ι → C[p]) (hv : ∀ i, (v i).val = q (x i)) (hn : ∀ i, v i ≠ 0) :
    LinearIndependent (ZMod p) v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let y (k : ι) := (c k).val • x k
  have hy (k : ι) : q (y k) = (c k • v k).val := by
    rw [torsion_coeff, hv]
    exact map_nsmul q _ _
  have hsum : ∑ k, y k = 0 := by
    apply ht
    · rw [map_sum]
      simp_rw [hy]
      exact (map_sum (C[p]).subtype (fun k => c k • v k) Finset.univ).symm.trans
        (by rw [hc, map_zero])
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [y, hs k t (hoff k).symm]
  have hcoord : y i (σ i) = 0 := by
    have e := congrFun hsum (σ i)
    rw [Finset.sum_apply, Finset.sum_eq_single i] at e
    · exact e
    · intro k _ hki
      simp [y, hs k _ (fun h => hki (σ.injective h.symm))]
    · simp
  have hzero : y i = 0 := by
    funext j
    by_cases hj : j = σ i
    · subst j; exact hcoord
    · simp [y, hs i j hj]
  have hz : c i • v i = 0 := by
    apply Subtype.ext
    rw [← hy, hzero, map_zero]
    rfl
  exact (smul_eq_zero.mp hz).resolve_right (hn i)

/-- The span loses at most one dimension, even when the kernel meets a coordinate. -/
theorem rank_bound [Nonempty κ] [Fintype ι] [Finite C]
    (q : (∀ j, G j) →+ C) [IsAddCyclic q.ker] {e : ℕ} (hker : Nat.card q.ker = p ^ e)
    (σ : ι ↪ κ) (x : ι → ∀ j, G j) (hs : ∀ i j, j ≠ σ i → x i j = 0)
    (v : ι → C[p]) (hv : ∀ i, (v i).val = q (x i)) (hn : ∀ i, v i ≠ 0) :
    Fintype.card ι - 1 ≤ finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)) := by
  classical
  obtain ⟨t, ht⟩ := faithful_coordinate q hker
  let J := {i : ι // ¬ σ i = t}
  let σ' : J ↪ κ := ⟨fun i => σ i.val, fun _ _ h => Subtype.ext (σ.injective h)⟩
  let w (i : J) := v i.val
  have hw : LinearIndependent (ZMod p) w :=
    independent_off q t ht σ' (fun i => i.property) (fun i => x i.val)
      (fun i => hs i.val) w (fun i => hv i.val) (fun i => hn i.val)
  have hc : Fintype.card {i // σ i = t} ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr ⟨fun i j =>
      Subtype.ext (σ.injective (i.property.trans j.property.symm))⟩
  have hJ : Fintype.card J = Fintype.card ι - Fintype.card {i // σ i = t} :=
    Fintype.card_subtype_compl (fun i => σ i = t)
  have sub : Set.range w ⊆ Set.range v := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  calc
    _ ≤ Fintype.card J := by omega
    _ = finrank (ZMod p) (Submodule.span (ZMod p) (Set.range w)) := (finrank_span_eq_card hw).symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono sub)

/-- Simultaneous separation on the p-torsion followed by extension to the group. -/
theorem character_of_rank [Fintype ι] [Finite C] (hp : 2 < p)
    (v : ι → C[p]) (hn : ∀ i, v i ≠ 0)
    (hr : Fintype.card ι - 1 ≤ finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v))) :
    ∃ χ : AddChar C ℂ, ∀ i, χ (v i).val ≠ 1 := by
  have two : (1 : ZMod p) + 1 ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    intro he
    apply h
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using he
  obtain ⟨f, hf⟩ := DucciIVLines.exists_form two v hn hr
  let φ : AddChar C[p] ℂ := ZMod.stdAddChar.compAddMonoidHom f.toAddMonoidHom
  obtain ⟨χ, hχ⟩ := extend_character C[p] φ
  refine ⟨χ, ?_⟩
  intro i
  rw [hχ]
  change ZMod.stdAddChar (f (v i)) ≠ 1
  rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one, Ne, ZMod.injective_stdAddChar.eq_iff]
  exact hf i

/-- A single character detects all the specified nonzero coordinate images. -/
theorem exists_character [Nonempty κ] [Fintype ι] [Finite C] (hp : 2 < p)
    (q : (∀ j, G j) →+ C) [IsAddCyclic q.ker] {e : ℕ} (hker : Nat.card q.ker = p ^ e)
    (hC : ∀ z : C, ∃ n : ℕ, (p ^ n) • z = 0)
    (σ : ι ↪ κ) (U : ι → AddSubgroup (∀ j, G j))
    (hs : ∀ i, ∀ x ∈ U i, ∀ j, j ≠ σ i → x j = 0) (hn : ∀ i, ¬ U i ≤ q.ker) :
    ∃ χ : AddChar C ℂ, ∀ i, ∃ x ∈ U i, χ (q x) ≠ 1 := by
  choose x hx hx0 hxp using fun i => lift_line q hC (U i) (hn i)
  let v (i : ι) : C[p] := ⟨q (x i), torsionBy.nsmul_iff.mpr (hxp i)⟩
  have hv : ∀ i, v i ≠ 0 := fun i h => hx0 i (congrArg Subtype.val h)
  have hr := rank_bound q hker σ x (fun i => hs i (x i) (hx i)) v (fun _ => rfl) hv
  obtain ⟨χ, hχ⟩ := character_of_rank hp v hv hr
  exact ⟨χ, fun i => ⟨x i, hx i, hχ i⟩⟩

/-- At most one nontrivial coordinate subgroup lies in the cyclic kernel. -/
theorem trapped_unique [Nonempty κ]
    (q : (∀ j, G j) →+ C) [IsAddCyclic q.ker] {e : ℕ} (hker : Nat.card q.ker = p ^ e)
    (σ : ι ↪ κ) (U : ι → AddSubgroup (∀ j, G j))
    (hs : ∀ i, ∀ x ∈ U i, ∀ j, j ≠ σ i → x j = 0)
    {i j : ι} (hi : U i ≠ ⊥) (hj : U j ≠ ⊥) (hi' : U i ≤ q.ker) (hj' : U j ≤ q.ker) :
    i = j := by
  obtain ⟨t, ht⟩ := faithful_coordinate q hker
  have only (k : ι) (hn : U k ≠ ⊥) (h : U k ≤ q.ker) : t = σ k := by
    by_contra he
    apply hn
    apply eq_bot_iff.mpr
    intro x hx
    exact ht x (h hx) (hs k x hx t he)
  exact σ.injective ((only i hi hi').symm.trans (only j hj hj'))

/-- The active set can depend on the surviving character. Uniqueness concerns
all indices with nontrivial coordinate subgroup, not just the active set. -/
theorem active_line [Nonempty κ] [Fintype ι] [Finite C] (hp : 2 < p)
    (q : (∀ j, G j) →+ C) [IsAddCyclic q.ker] {e : ℕ} (hker : Nat.card q.ker = p ^ e)
    (hC : ∀ z : C, ∃ n : ℕ, (p ^ n) • z = 0)
    (σ : ι ↪ κ) (U : ι → AddSubgroup (∀ j, G j))
    (hs : ∀ i, ∀ x ∈ U i, ∀ j, j ≠ σ i → x j = 0)
    (active : Set ι) (hn : ∀ i ∈ active, U i ≠ ⊥)
    (hblock : ∀ χ : AddChar C ℂ, ∃ i ∈ active, ∀ x ∈ U i, χ (q x) = 1) :
    ∃ i ∈ active, U i ≠ ⊥ ∧ U i ≤ q.ker ∧ ∀ j, U j ≠ ⊥ → U j ≤ q.ker → j = i := by
  classical
  by_cases h : ∃ i ∈ active, U i ≤ q.ker
  · obtain ⟨i, hi, hkeri⟩ := h
    refine ⟨i, hi, hn i hi, hkeri, ?_⟩
    exact fun j hj hj' => trapped_unique q hker σ U hs hj (hn i hi) hj' hkeri
  · let τ : active ↪ κ := ⟨fun i => σ i.val, fun _ _ he => Subtype.ext (σ.injective he)⟩
    have hne : ∀ i : active, ¬ U i.val ≤ q.ker :=
      fun i hu => h ⟨i.val, i.property, hu⟩
    obtain ⟨χ, hχ⟩ := exists_character hp q hker hC τ (fun i => U i.val) (fun i => hs i.val) hne
    obtain ⟨i, hi, he⟩ := hblock χ
    obtain ⟨x, hx, hnx⟩ := hχ ⟨i, hi⟩
    exact (hnx (he x hx)).elim

variable {D : Type*} [AddCommGroup D] {P : Type*} [AddCommGroup P]

/-- The support condition counted by R after the decomposition into primary parts.
The image at i consists of the pairs (q x, y) with x in U i and y in W i. -/
def Avoids (q : P →+ C) (U : ι → AddSubgroup P) (W : ι → AddSubgroup D)
    (ρ : AddChar (C × D) ℂ) : Prop :=
  ∀ i, ∃ x ∈ U i, ∃ y ∈ W i, ρ (q x, y) ≠ 1

/-- An index is active for η when η is trivial on its prime-to-p component.
The survival condition counted by T asks for a nontrivial p-part at every such index. -/
def Survives (U : ι → AddSubgroup P) (W : ι → AddSubgroup D) (η : AddChar D ℂ) : Prop :=
  ∀ i, (∀ y ∈ W i, η y = 1) → U i ≠ ⊥

/-- Restriction gives the implication on character sets behind R positive implies T positive. -/
theorem restrict_survives (q : P →+ C) (U : ι → AddSubgroup P) (W : ι → AddSubgroup D)
    {ρ : AddChar (C × D) ℂ} (h : Avoids q U W ρ) :
    Survives U W (ρ.compAddMonoidHom (AddMonoidHom.inr C D)) := by
  intro i hi hbot
  obtain ⟨x, hx, y, hy, hn⟩ := h i
  rw [hbot, AddSubgroup.mem_bot] at hx
  rw [hx, map_zero] at hn
  exact hn (hi y hy)

/-- If no character detects every full image, each p-character vanishes on an active one. -/
theorem block_of_empty (q : P →+ C) (U : ι → AddSubgroup P) (W : ι → AddSubgroup D)
    (hR : ¬ ∃ ρ : AddChar (C × D) ℂ, Avoids q U W ρ) (η : AddChar D ℂ) (χ : AddChar C ℂ) :
    ∃ i, (∀ y ∈ W i, η y = 1) ∧ ∀ x ∈ U i, χ (q x) = 1 := by
  by_contra h
  apply hR
  let ρ := χ.compAddMonoidHom (AddMonoidHom.fst C D) *
           η.compAddMonoidHom (AddMonoidHom.snd C D)
  refine ⟨ρ, ?_⟩
  intro i
  by_cases a : ∀ y ∈ W i, η y = 1
  · have b : ¬ ∀ x ∈ U i, χ (q x) = 1 := fun e => h ⟨i, a, e⟩
    push Not at b
    obtain ⟨x, hx, hx'⟩ := b
    refine ⟨x, hx, 0, (W i).zero_mem, ?_⟩
    change χ (q x) * η 0 ≠ 1
    rwa [η.map_zero_eq_one, mul_one]
  · push Not at a
    obtain ⟨y, hy, hy'⟩ := a
    refine ⟨0, (U i).zero_mem, y, hy, ?_⟩
    change χ (q 0) * η y ≠ 1
    rwa [map_zero, χ.map_zero_eq_one, one_mul]

/-- The prime-order lines lemma at the level of characters. Its two count assumptions
are expressed as emptiness and membership, without postulating the rank of the lines. -/
theorem lines [Nonempty κ] [Fintype ι] [Finite C] (hp : 2 < p)
    (q : (∀ j, G j) →+ C) [IsAddCyclic q.ker] {e : ℕ} (hker : Nat.card q.ker = p ^ e)
    (hC : ∀ z : C, ∃ n : ℕ, (p ^ n) • z = 0)
    (σ : ι ↪ κ) (U : ι → AddSubgroup (∀ j, G j)) (W : ι → AddSubgroup D)
    (hs : ∀ i, ∀ x ∈ U i, ∀ j, j ≠ σ i → x j = 0)
    (hR : ¬ ∃ ρ : AddChar (C × D) ℂ, Avoids q U W ρ)
    (η : AddChar D ℂ) (hη : Survives U W η) :
    ∃ i, (∀ y ∈ W i, η y = 1) ∧ U i ≠ ⊥ ∧ U i ≤ q.ker ∧
        ∀ j, U j ≠ ⊥ → U j ≤ q.ker → j = i := by
  exact active_line hp q hker hC σ U hs {i | ∀ y ∈ W i, η y = 1} hη
    (block_of_empty q U W hR η)

end DucciIVCharacters
