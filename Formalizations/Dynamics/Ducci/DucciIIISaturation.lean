/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Ducci III: finiteness of the saturation quotient

Let `K` be a number field and `g₁, …, g_k` units of `K` that are algebraic integers. The set of
classes in `Kˣ / ⟨g⟩` of the elements `α` with some power `α ^ m` in `⟨g⟩` is finite. The proof
reduces each class to a representative whose `m`-th power is a product of `g_i ^ a_i` with
`a_i < m`, bounds all its conjugates, and applies Northcott's theorem for integral elements.

## Main results

* `V451.ducci3_saturation_finite`: the saturation of a finitely generated subgroup of units has finite image in the quotient

## References

* C. Marín, *Densities of Ducci shifts*, preprint (2026), no DOI yet; Lemma `lem:saturation`.
-/

@[expose] public section

open MeasureTheory
open scoped Classical

noncomputable section
namespace V451

theorem ducci3_aux_span_iff {G : Type*} [CommGroup G] {k : ℕ}
    (g : Fin k → G) (x : G) :
    x ∈ Subgroup.closure (Set.range g) ↔
      ∃ e : Fin k → ℤ, (∏ i, g i ^ e i) = x := by
  classical
  let S : Subgroup G :=
    { carrier := {x | ∃ e : Fin k → ℤ, (∏ i, g i ^ e i) = x}
      one_mem' := ⟨fun _ => 0, by simp⟩
      mul_mem' := by
        rintro x y ⟨e, rfl⟩ ⟨f, rfl⟩
        exact ⟨fun i => e i + f i, by simp [zpow_add, Finset.prod_mul_distrib]⟩
      inv_mem' := by
        rintro x ⟨e, rfl⟩
        exact ⟨fun i => -e i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩ }
  have hS : Subgroup.closure (Set.range g) ≤ S := by
    apply (Subgroup.closure_le S).2
    rintro x ⟨i, rfl⟩
    exact ⟨fun j => if j = i then 1 else 0, by simp⟩
  constructor
  · exact fun hx => hS hx
  · rintro ⟨e, rfl⟩
    apply Subgroup.prod_mem
    intro i _
    have hgi : g i ∈ Subgroup.closure (Set.range g) :=
      Subgroup.subset_closure (Set.mem_range_self i)
    exact (Subgroup.closure (Set.range g)).zpow_mem hgi (e i)

theorem ducci3_aux_reduce_exponents {G : Type*} [CommGroup G] {k : ℕ}
    (g : Fin k → G) {α : G} {m : ℕ} (hm : 0 < m)
    (hα : α ^ m ∈ Subgroup.closure (Set.range g)) :
    ∃ (β : G) (a : Fin k → ℕ),
      (∀ i, a i < m) ∧ β ^ m = ∏ i, g i ^ a i ∧
      (QuotientGroup.mk β : G ⧸ Subgroup.closure (Set.range g)) =
        QuotientGroup.mk α := by
  classical
  obtain ⟨e, he⟩ := (ducci3_aux_span_iff g (α ^ m)).1 hα
  let q : Fin k → ℤ := fun i => e i / (m : ℤ)
  let a : Fin k → ℕ := fun i => (e i % (m : ℤ)).toNat
  let u : G := ∏ i, g i ^ q i
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have ha0 (i : Fin k) : 0 ≤ e i % (m : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hmZ)
  have ha (i : Fin k) : a i < m := by
    have := Int.emod_lt_of_pos (e i) hmZ
    dsimp [a]
    omega
  have hpow : (α / u) ^ m = ∏ i, g i ^ a i := by
    dsimp [u]
    rw [div_pow, ← he, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast (g i ^ q i) m, ← zpow_mul, div_eq_mul_inv, ← zpow_sub,
      ← zpow_natCast (g i) (a i)]
    congr 1
    dsimp [q, a]
    rw [Int.toNat_of_nonneg (ha0 i)]
    have := Int.emod_add_ediv_mul (e i) (m : ℤ)
    omega
  refine ⟨α / u, a, ha, hpow, ?_⟩
  apply QuotientGroup.eq_iff_div_mem.2
  have hu : u ∈ Subgroup.closure (Set.range g) :=
    (ducci3_aux_span_iff g u).2 ⟨q, rfl⟩
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    (Subgroup.closure (Set.range g)).inv_mem hu

theorem ducci3_saturation_finite {K : Type*} [Field K] [NumberField K] {k : ℕ} (g : Fin k → Kˣ)
    (hg : ∀ i, IsIntegral ℤ ((g i : Kˣ) : K)) :
    Set.Finite ((QuotientGroup.mk : Kˣ → Kˣ ⧸ Subgroup.closure (Set.range g)) ''
      {α : Kˣ | ∃ m : ℕ, 0 < m ∧ α ^ m ∈ Subgroup.closure (Set.range g)}) := by
  classical
  let M : Fin k → ℝ := fun i => 1 + ∑ φ : K →+* ℂ, ‖φ (g i : K)‖
  have hM (i : Fin k) : 1 ≤ M i := by
    have hs : 0 ≤ ∑ φ : K →+* ℂ, ‖φ (g i : K)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [M]
    linarith
  have hbound (i : Fin k) (φ : K →+* ℂ) : ‖φ (g i : K)‖ ≤ M i := by
    have hs : ‖φ (g i : K)‖ ≤ ∑ ψ : K →+* ℂ, ‖ψ (g i : K)‖ :=
      Finset.single_le_sum
        (f := fun ψ : K →+* ℂ => ‖ψ (g i : K)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
    dsimp [M]
    linarith
  let T : Set Kˣ := {β | IsIntegral ℤ (β : K) ∧
    ∀ φ : K →+* ℂ, ‖φ (β : K)‖ ≤ ∏ i, M i}
  have hT : T.Finite := by
    exact Set.Finite.preimage Units.val_injective.injOn
      (NumberField.Embeddings.finite_of_norm_le K ℂ (∏ i, M i))
  apply (hT.image (QuotientGroup.mk : Kˣ →
    Kˣ ⧸ Subgroup.closure (Set.range g))).subset
  rintro _ ⟨α, ⟨m, hm, hα⟩, rfl⟩
  obtain ⟨β, a, ha, hpow, hcoset⟩ := ducci3_aux_reduce_exponents g hm hα
  refine ⟨β, ?_, hcoset⟩
  have hpowK : (β : K) ^ m = ∏ i, (g i : K) ^ a i := by
    simpa using congrArg (fun u : Kˣ => (u : K)) hpow
  constructor
  · apply IsIntegral.of_pow hm
    rw [hpowK]
    exact IsIntegral.prod _ fun i _ => (hg i).pow (a i)
  · intro φ
    apply le_of_pow_le_pow_left₀ (ne_of_gt hm)
      (Finset.prod_nonneg fun i _ => (zero_le_one.trans (hM i)))
    have hn : ‖φ (β : K)‖ ^ m = ∏ i, ‖φ (g i : K)‖ ^ a i := by
      simpa only [map_pow, map_prod, norm_pow, norm_prod] using
        congrArg (fun x : K => ‖φ x‖) hpowK
    rw [hn, ← Finset.prod_pow]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact (pow_le_pow_left₀ (norm_nonneg _) (hbound i φ) (a i)).trans
        (pow_le_pow_right₀ (hM i) (Nat.le_of_lt (ha i)))

end V451
