/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Integral obstruction by orbit of weights and conservation of the chiral index

Formalizes `th:triangulos` for the coefficient model of the paper. Each index runs over the
distinct values of an orbit. The diagonals that do not occur are completed arbitrarily, with no
effect on the quotient. One local symmetry leaves only the column and the other swaps the two
entries.

The proof is valid for every nonzero finite cardinality. It includes the sum of the brane and
volume contributions with the local parities and the cancellation of masses that pair conjugate
weights. The orbit model is the starting point and no system of physical fields is constructed.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Finset

namespace GHUX.Triangles

variable {ι : Type*}

/-- Antisymmetric part, with integer coefficients. -/
def delta (c : ι → ι → ℤ) (i j : ι) := c i j - c j i

/-- Sum of defects around an oriented triangle. -/
def cycle (c : ι → ι → ℤ) (i j k : ι) := delta c i j + delta c j k + delta c k i

/-- One column-constant contribution and one symmetric. -/
def Local (c : ι → ι → ℤ) : Prop :=
  ∃ (A : ι → ℤ) (B : ι → ι → ℤ), (∀ i j, B i j = B j i) ∧ ∀ i j, c i j = A j + B i j

private theorem from_local {c : ι → ι → ℤ} (hc : Local c) (i j k : ι) :
    cycle c i j k = 0 := by
  obtain ⟨A,B,hB,h⟩ := hc
  unfold cycle delta
  rw [h,h,h,h,h,h,hB i j,hB j k,hB k i]
  ring

private theorem from_anchor {c : ι → ι → ℤ} (a : ι)
    (h : ∀ i j, cycle c a i j = 0) : Local c := by
  refine ⟨delta c a,fun i j => c i j - delta c a j,?_,fun i j => by ring⟩
  intro i j
  have hh := h i j
  unfold cycle delta at hh
  unfold delta
  linear_combination hh

/-- T2. Triangles with distinct vertices are necessary and sufficient. -/
theorem triangle_criterion (a : ι) (c : ι → ι → ℤ) :
    Local c ↔ ∀ i j k, i ≠ j → j ≠ k → k ≠ i → cycle c i j k = 0 := by
  refine ⟨fun h i j k _ _ _ => from_local h i j k,fun h => from_anchor a ?_⟩
  intro i j
  by_cases hai : a = i
  · subst i; unfold cycle delta; ring
  by_cases hij : i = j
  · subst j; unfold cycle delta; ring
  by_cases hja : j = a
  · subst j; unfold cycle delta; ring
  exact h a i j hai hij hja

/-- The diagonal entries can be changed without altering the obstruction. -/
theorem ignore_diagonal (a : ι) (c d : ι → ι → ℤ) (h : ∀ i j, i ≠ j → c i j = d i j) :
    Local c ↔ Local d := by
  have eq (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      cycle c i j k = cycle d i j k := by
    unfold cycle delta
    rw [h i j hij,h j i hij.symm,h j k hjk,h k j hjk.symm,h k i hki,h i k hki.symm]
  rw [triangle_criterion a, triangle_criterion a]
  exact ⟨fun h' i j k x y z => (eq i j k x y z).symm.trans (h' i j k x y z),
    fun h' i j k x y z => (eq i j k x y z).trans (h' i j k x y z)⟩

section Rank

variable [LinearOrder ι] [Fintype ι]

/-- Indices of the integral basis of obstructions with anchor vertex a. -/
def pairs (a : ι) := ((univ.erase a).offDiag).filter (fun p => p.1 < p.2)

private theorem pair_mem {a i j : ι} : (i,j) ∈ pairs a ↔ i ≠ a ∧ j ≠ a ∧ i < j := by
  simp only [pairs,mem_filter,mem_offDiag,mem_erase,mem_univ,and_true]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,h.2.2.ne⟩,h.2.2⟩⟩

/-- Coordinates of the defect on the triangles of the basis. -/
def coordinates (a : ι) : (ι → ι → ℤ) →ₗ[ℤ] (↥(pairs a) → ℤ) where
  toFun c p := cycle c a p.1.1 p.1.2
  map_add' c d := by
    funext p
    simp only [Pi.add_apply,cycle,delta]
    ring
  map_smul' z c := by
    funext p
    simp only [RingHom.id_apply,Pi.smul_apply,cycle,delta,zsmul_eq_mul,Int.cast_id]
    ring

/-- The kernel is not limited to the rational saturation of the allowed contributions. It is
exactly their sum over the integers. -/
theorem ker_coordinates (a : ι) (c : ι → ι → ℤ) :
    c ∈ LinearMap.ker (coordinates a) ↔ Local c := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h => from_anchor a ?_,fun h => funext (fun p => from_local h a p.1.1 p.1.2)⟩
  intro i j
  by_cases hi : i = a
  · subst i; unfold cycle delta; ring
  by_cases hj : j = a
  · subst j; unfold cycle delta; ring
  rcases lt_trichotomy i j with hij|hij|hij
  · exact congrFun h ⟨(i,j), pair_mem.mpr ⟨hi,hj,hij⟩⟩
  · subst j; unfold cycle delta; ring
  have hh : cycle c a j i = 0 := congrFun h ⟨(j,i), pair_mem.mpr ⟨hj,hi,hij⟩⟩
  unfold cycle delta at *
  linear_combination -hh

/-- Integral realization of any vector by coefficients on distinct pairs that do not contain the
anchor. -/
theorem onto_coordinates (a : ι) : Function.Surjective (coordinates a) := by
  intro w
  let c : ι → ι → ℤ := fun i j => if h : (i,j) ∈ pairs a then w ⟨(i,j),h⟩ else 0
  refine ⟨c,?_⟩
  funext p
  obtain ⟨⟨i,j⟩,hp⟩ := p
  obtain ⟨hi,hj,hij⟩ := pair_mem.mp hp
  have no₁ (x : ι) : (a,x) ∉ pairs a := fun h => (pair_mem.mp h).1 rfl
  have no₂ (x : ι) : (x,a) ∉ pairs a := fun h => (pair_mem.mp h).2.1 rfl
  have no₃ : (j,i) ∉ pairs a := fun h => hij.not_gt (pair_mem.mp h).2.2
  change cycle c a i j = w ⟨(i,j),hp⟩
  simp only [cycle,delta,c,dite_eq_right (no₁ i),dite_eq_right (no₂ i),dite_eq_right (no₁ j),
    dite_eq_right (no₂ j),dite_eq_right no₃,dite_eq_left hp,sub_zero,add_zero,zero_add]

/-- The quotient is explicitly identified with a power of ℤ. -/
noncomputable def quotient_coordinates (a : ι) :
    ((ι → ι → ℤ) ⧸ LinearMap.ker (coordinates a)) ≃ₗ[ℤ] (↥(pairs a) → ℤ) :=
  LinearMap.quotKerEquivOfSurjective _ (onto_coordinates a)

/-- T2. Number of generators of the free basis. -/
theorem coordinate_count (a : ι) :
    Fintype.card ↥(pairs a) = (Fintype.card ι - 1)*(Fintype.card ι - 2)/2 := by
  let v := univ.erase a
  let s := v.offDiag
  have eq : #(s.filter (fun p => p.1 < p.2)) = #(s.filter (fun p => ¬p.1 < p.2)) := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h,k⟩ := mem_filter.mp hp
      obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp h
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hj,hi,hn.symm⟩,not_lt.mpr k.le⟩
    · intro p hp
      obtain ⟨h,k⟩ := mem_filter.mp hp
      obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp h
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hj,hi,hn.symm⟩,(not_lt.mp k).lt_of_ne hn.symm⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have count := card_filter_add_card_filter_not (s:=s) (fun p => p.1 < p.2)
  rw [← eq,← Nat.mul_two] at count
  have he : #s = (Fintype.card ι - 1)*(Fintype.card ι - 2) := by
    unfold s v
    rw [offDiag_card,card_erase_of_mem (mem_univ a),card_univ,
      show Fintype.card ι - 2 = Fintype.card ι - 1 - 1 by omega,
      Nat.mul_sub (Fintype.card ι - 1) (Fintype.card ι - 1) 1,Nat.mul_one]
  rw [Fintype.card_coe,← he,← count]
  exact (Nat.mul_div_cancel _ (by decide : 0 < 2)).symm

end Rank

/-- A brane term of one of the two types, or a volume block of multiplicity k. A true indicator
marks negative parity. -/
def Allowed (c : ι → ι → ℤ) : Prop :=
  (∃ g : ι → ℤ, ∀ i j, c i j = g j) ∨ (∀ i j, c i j = c j i) ∨
    ∃ (k : ℤ) (p : ι → Bool) (q : ι → ι → Bool), (∀ i j, q i j = q j i) ∧
      ∀ i j, c i j = k - (if p j then k else 0) - (if q i j then k else 0)

private theorem local_term {c : ι → ι → ℤ} (h : Allowed c) : Local c := by
  rcases h with ⟨g,hg⟩|hs|⟨k,p,q,hq,hc⟩
  · exact ⟨g,fun _ _ => 0,fun _ _ => rfl,fun i j => by rw [hg,add_zero]⟩
  · exact ⟨fun _ => 0,c,hs,fun i j => by rw [zero_add]⟩
  · exact ⟨fun j => k - (if p j then k else 0),
      fun i j => -(if q i j then k else 0),
      fun i j => by dsimp only; rw [hq],fun i j => by rw [hc,sub_eq_add_neg]⟩

private theorem local_sum {κ : Type*} [Fintype κ] [LinearOrder ι] [Fintype ι]
    (a : ι) (c : κ → ι → ι → ℤ) (h : ∀ l, Allowed (c l)) : Local (∑ l, c l) := by
  rw [← ker_coordinates a]
  exact Submodule.sum_mem _ (fun l _ => (ker_coordinates a _).mpr (local_term (h l)))

/-- Left minus right index with conjugation of weights. Distinct coordinates are allowed for the
values of the dual orbit. -/
def chiral {κ : Type*} (σ : ι → κ) (c : ι → ι → ℤ) (d : κ → κ → ℤ) :=
  fun i j => c i j - d (σ i) (σ j)

private theorem local_chiral {κ : Type*} {c : ι → ι → ℤ} {d : κ → κ → ℤ}
    (σ : ι → κ) (hc : Local c) (hd : Local d) : Local (chiral σ c d) := by
  obtain ⟨A,B,hB,h⟩ := hc
  obtain ⟨A',B',hB',h'⟩ := hd
  exact ⟨fun i => A i - A' (σ i),fun i j => B i j - B' (σ i) (σ j),
    fun i j => by dsimp only; rw [hB,hB'],fun i j => by rw [chiral,h,h']; ring⟩

/-- T2. The initial index and its chiral version belong to the local characters. Each invariant
mass removes the same conjugate weight in both terms. -/
theorem chiral_invariant [LinearOrder ι] [Fintype ι]
    {κ μ ν : Type*} [LinearOrder κ] [Fintype κ] [Fintype μ] [Fintype ν]
    (a : ι) (b : κ) (σ : ι → κ)
    (c : μ → ι → ι → ℤ) (d : ν → κ → κ → ℤ)
    (hc : ∀ l, Allowed (c l)) (hd : ∀ l, Allowed (d l))
    (p : ι → ι → ℤ) (q : κ → κ → ℤ)
    (hpair : ∀ i j, p i j = q (σ i) (σ j)) :
    let F := ∑ l, c l
    let G := ∑ l, d l
    Local F ∧ Local (chiral σ F G) ∧
      chiral σ (F-p) (G-q) = chiral σ F G ∧ Local (chiral σ (F-p) (G-q)) := by
  intro F G
  have hf : Local F := local_sum a c hc
  have hg : Local G := local_sum b d hd
  have he : chiral σ (F-p) (G-q) = chiral σ F G := by
    funext i j
    simp only [chiral,Pi.sub_apply,hpair]
    ring
  exact ⟨hf, local_chiral σ hf hg, he, by rw [he]; exact local_chiral σ hf hg⟩

end GHUX.Triangles
