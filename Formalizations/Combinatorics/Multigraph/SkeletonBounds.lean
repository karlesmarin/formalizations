/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.Multigraph.SpanningTrees
public import Formalizations.Combinatorics.SimpleGraph.MatrixTree.Kirchhoff
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Counting bounds and bounds on a fixed skeleton

The matrix-tree theorem with edge weights for multigraphs, the arithmetic-geometric mean bound for
the number of spanning trees, and two upper bounds for the multigraphs with given multiplicities on
a skeleton.

## Main results

* `Multitree.det_weighted_eq_sum_trees`: weighted matrix-tree theorem
* `Multitree.counting_bounds`: `τ ≤ C(m, n-1)` and `τ ≤ (2m/(n-1))^(n-1)/n`
* `Multitree.skeleton_bounds`: `τ(G) ≤ τ(S) P(n-1, r)` and `τ(G) ≤ τ(S) ∏ (1 + x_f N_f / τ(S))`
* `Multitree.prod_le_maxProd`: a product of `k` naturals with sum at most `k + r` is at most `P(k, r)`
* `Multitree.exists_prod_eq_maxProd`: `P(k, r)` is attained by integers `≥ 1` with sum `k + r`

## References

* C. Marín, *Maximum number of spanning trees of a multigraph with m edges: exact values for m ≤
  22*, Zenodo (2026), doi:10.5281/zenodo.24561280, `lem:skel`.
-/

@[expose] public section

namespace Multitree

open Finset Matrix
open scoped SimpleGraph

variable {V E : Type*}

/-! ### The weighted matrix-tree theorem -/

section MatrixTree

variable [Fintype V] [LinearOrder V]

/-- The oriented vertex-copy incidence matrix. -/
noncomputable def inc (G : E → Sym2 V) : Matrix V E ℝ := by
  classical exact .of fun v e => (⊤ : SimpleGraph V).orientedIncMatrix ℝ v (G e)

/-- The same matrix without the row of the root `v₀`. -/
noncomputable def incR (G : E → Sym2 V) (v₀ : V) : Matrix {v // v ≠ v₀} E ℝ :=
  (inc G).submatrix Subtype.val id

theorem sum_inc {G : E → Sym2 V} (hG : Loopless G) (e : E) : ∑ v, inc G v e = 0 := by
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b, G e = s(a, b) := ⟨_, _, (Quot.out_eq (G e)).symm⟩
  have hne : a ≠ b := fun h => hG e (by rw [hab]; exact h)
  have hadj : (⊤ : SimpleGraph V).Adj a b := hne
  simp only [inc, Matrix.of_apply, hab]
  have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({a, b} : Finset V) →
      (⊤ : SimpleGraph V).orientedIncMatrix ℝ v s(a, b) = 0 := by
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    refine SimpleGraph.orientedIncMatrix_of_notMem_incidenceSet _ fun hmem => ?_
    rcases Sym2.mem_iff.1 hmem.2 with rfl | rfl
    · exact hv.1 rfl
    · exact hv.2 rfl
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) hsupp, Finset.sum_pair hne]
  exact SimpleGraph.orientedIncMatrix_apply_add_apply_of_adj _ hadj

theorem sum_inc_sq {G : E → Sym2 V} (hG : Loopless G) (e : E) :
    ∑ v, inc G v e * inc G v e = 2 := by
  classical
  simp only [inc, Matrix.of_apply, SimpleGraph.orientedIncMatrix_mul_self]
  have he : G e ∈ (⊤ : SimpleGraph V).edgeSet := by
    rw [SimpleGraph.edgeSet_top, Set.mem_compl_iff]; exact hG e
  exact SimpleGraph.sum_incMatrix_apply_of_mem_edgeSet (R := ℝ) (⊤ : SimpleGraph V) he

variable [Fintype E] [DecidableEq E] [LinearOrder E]

omit [Fintype E] [DecidableEq E] in
/-- The squared maximal minor selected by `n - 1` copies is `1` for a spanning tree and `0`
otherwise. -/
theorem sq_det_incR {G : E → Sym2 V} (hG : Loopless G) (v₀ : V) (S : Finset E)
    (hS : S.card = Fintype.card {v // v ≠ v₀}) [Decidable (IsTree G S)] :
    ((incR G v₀).submatrix (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2
      = if IsTree G S then 1 else 0 := by
  classical
  have hv : Fintype.card {v // v ≠ v₀} + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card]; exact SimpleGraph.card_ne_root_add_one v₀
  by_cases hinj : Set.InjOn G S
  swap
  · rw [ite_eq_right fun h => hinj h.injOn]
    obtain ⟨a, ha, b, hb, hab, hne⟩ : ∃ a ∈ S, ∃ b ∈ S, G a = G b ∧ a ≠ b := by
      simpa [Set.InjOn] using hinj
    obtain ⟨i, rfl⟩ : ∃ i, S.orderEmbOfFin hS i = a := by
      rwa [← Set.mem_range, Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ : ∃ j, S.orderEmbOfFin hS j = b := by
      rwa [← Set.mem_range, Finset.range_orderEmbOfFin]
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [Matrix.det_zero_of_column_eq hij fun k => by
      simp only [incR, inc, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hab]]
    simp
  · set T : Finset (Sym2 V) := S.image G with hT
    have hTc : T.card = Fintype.card {v // v ≠ v₀} := by
      rw [hT, Finset.card_image_of_injOn hinj, hS]
    have hsub : (T : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).edgeSet := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [SimpleGraph.edgeSet_top, Set.mem_compl_iff]
      exact hG e
    have h1 := SimpleGraph.sq_det_minor_eq_ite ℝ (⊤ : SimpleGraph V) v₀ T hTc
    have htree : IsTree G S ↔
        ↑T ⊆ (⊤ : SimpleGraph V).edgeSet ∧ (SimpleGraph.fromEdgeSet (↑T : Set (Sym2 V))).Connected := by
      unfold IsTree
      rw [spans_iff_preconnected, hT, Finset.coe_image] at *
      have : Nonempty V := ⟨v₀⟩
      constructor
      · exact fun h => ⟨hsub, ⟨h.2⟩⟩
      · exact fun h => ⟨by rw [hS]; exact hv, h.2.preconnected⟩
    have h2 : (if IsTree G S then (1 : ℝ) else 0)
        = ((SimpleGraph.reducedIncMatrix ℝ (⊤ : SimpleGraph V) v₀).submatrix
          (Fintype.equivFin {v // v ≠ v₀}).symm (T.orderEmbOfFin hTc)).det ^ 2 := by
      rw [h1]
      exact if_congr htree rfl rfl
    rw [h2]
    -- the two minors differ by a permutation of the columns
    have hmem : ∀ i, G (S.orderEmbOfFin hS i) ∈ T := fun i =>
      Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)
    set k := Fintype.card {v // v ≠ v₀}
    have hbij : Function.Bijective fun i : Fin k => (⟨_, hmem i⟩ : {x // x ∈ T}) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j h => ?_, by rw [Fintype.card_coe, Fintype.card_fin, hTc]⟩
      exact (S.orderEmbOfFin hS).injective (hinj (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.orderEmbOfFin_mem _ _ _) (congrArg Subtype.val h))
    set π : Equiv.Perm (Fin k) :=
      (Equiv.ofBijective _ hbij).trans (T.orderIsoOfFin hTc).toEquiv.symm with hπ
    have hπ_apply : ∀ i, T.orderEmbOfFin hTc (π i) = G (S.orderEmbOfFin hS i) := by
      intro i
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp [hπ]
    have hM : (incR G v₀).submatrix (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)
        = ((SimpleGraph.reducedIncMatrix ℝ (⊤ : SimpleGraph V) v₀).submatrix
          (Fintype.equivFin {v // v ≠ v₀}).symm (T.orderEmbOfFin hTc)).submatrix id π := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, hπ_apply, incR, inc, Matrix.of_apply,
        SimpleGraph.reducedIncMatrix]
    rw [hM, Matrix.det_permute', mul_pow]
    have hsgn : ((Equiv.Perm.sign π : ℤ) : ℝ) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [hsgn, one_mul]

/-- **Weighted matrix-tree theorem for multigraphs**: the determinant of the reduced weighted
Laplacian is the sum over the spanning trees of the products of the weights. -/
theorem det_weighted_eq_sum_trees {G : E → Sym2 V} (hG : Loopless G) (v₀ : V) (w : E → ℝ) :
    (incR G v₀ * diagonal w * (incR G v₀)ᵀ).det = ∑ T ∈ trees G, ∏ e ∈ T, w e := by
  classical
  have hv : Fintype.card {v // v ≠ v₀} + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card]; exact SimpleGraph.card_ne_root_add_one v₀
  rw [Matrix.det_mul_cauchyBinet]
  have hterm : ∀ S : {s : Finset E // s.card = Fintype.card {v // v ≠ v₀}},
      ((incR G v₀ * diagonal w).submatrix (Fintype.equivFin {v // v ≠ v₀}).symm
          (S.1.orderEmbOfFin S.2)).det
        * ((incR G v₀)ᵀ.submatrix (S.1.orderEmbOfFin S.2)
          (Fintype.equivFin {v // v ≠ v₀}).symm).det
        = if IsTree G S.1 then ∏ e ∈ S.1, w e else 0 := by
    intro S
    have h1 : (incR G v₀ * diagonal w).submatrix (Fintype.equivFin {v // v ≠ v₀}).symm
          (S.1.orderEmbOfFin S.2)
        = (incR G v₀).submatrix (Fintype.equivFin {v // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)
          * diagonal (fun i => w (S.1.orderEmbOfFin S.2 i)) := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.mul_diagonal,
        Matrix.submatrix_apply]
    have h2 : ∏ i, w (S.1.orderEmbOfFin S.2 i) = ∏ e ∈ S.1, w e := by
      have h := Finset.prod_image (f := w) (s := Finset.univ) (g := S.1.orderEmbOfFin S.2)
        fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h
      exact h.symm.trans (Finset.prod_congr (by convert Finset.image_orderEmbOfFin_univ S.1 S.2)
        fun _ _ => rfl)
    rw [h1, Matrix.det_mul, Matrix.det_diagonal, h2, ← Matrix.transpose_submatrix,
      Matrix.det_transpose, mul_right_comm, ← sq, sq_det_incR hG v₀ S.1 S.2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun S _ => hterm S]
  have hsub : trees G ⊆ Finset.univ.powersetCard (Fintype.card {v // v ≠ v₀}) := by
    intro T hT
    have := (mem_trees.1 hT).1
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
  rw [← Finset.sum_subtype (Finset.univ.powersetCard (Fintype.card {v // v ≠ v₀}))
    (fun s => by simp) (fun s => if IsTree G s then ∏ e ∈ s, w e else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun T => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, mem_trees]
  exact ⟨fun h => h.2, fun h => ⟨hsub (mem_trees.2 h), h⟩⟩

theorem det_eq_tau {G : E → Sym2 V} (hG : Loopless G) (v₀ : V) :
    (incR G v₀ * (incR G v₀)ᵀ).det = tau G := by
  have := det_weighted_eq_sum_trees hG v₀ 1
  rw [show diagonal (1 : E → ℝ) = 1 from diagonal_one, Matrix.mul_one] at this
  simpa [tau] using this

end MatrixTree

/-! ### The arithmetic-geometric mean bound -/

theorem det_le_trace_div_pow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    M.det ≤ (M.trace / Fintype.card n) ^ Fintype.card n := by
  have hev := hM.eigenvalues_nonneg
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => (Fintype.card n : ℝ)⁻¹) hM.isHermitian.eigenvalues
    (fun _ _ => by positivity) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
    (fun i _ => hev i)
  have hd : M.det = ∏ i, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.det_eq_prod_eigenvalues
  have ht : M.trace = ∑ i, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  rw [Real.finsetProd_rpow _ _ (fun i _ => hev i), ← Finset.mul_sum, ← hd, ← ht] at h
  have hd0 : 0 ≤ M.det := hd ▸ Finset.prod_nonneg fun i _ => hev i
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hd0 _) h (Fintype.card n)
  rw [Real.rpow_inv_natCast_pow hd0 Fintype.card_ne_zero] at h'
  rwa [div_eq_inv_mul]

private theorem count_bound_aux [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    [LinearOrder E] {G : E → Sym2 V} (hG : Loopless G) (hn : 2 ≤ Fintype.card V)
    (hm : 1 ≤ Fintype.card E) :
    (tau G : ℝ) ≤ 1 / Fintype.card V *
      (2 * Fintype.card E / (Fintype.card V - 1)) ^ (Fintype.card V - 1) := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨n, hn'⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  have hk : Fintype.card {v // v ≠ v₀} = n - 1 := by
    have := SimpleGraph.card_ne_root_add_one v₀; omega
  set m : ℝ := (Fintype.card E : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast hm
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by rw [← hn']; exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set a : ℝ := 2 * m / (n - 1) with ha
  have ha0 : 0 < a := div_pos (by linarith) hn1
  set c : ℝ := a / n with hc
  have hc0 : c ≠ 0 := (div_pos ha0 hn0).ne'
  set N := incR G v₀ with hN
  set L0 := N * Nᵀ with hL0
  -- the reduced matrix bordered by the constant direction
  set M : Matrix ({v // v ≠ v₀} ⊕ Unit) ({v // v ≠ v₀} ⊕ Unit) ℝ :=
    fromBlocks (L0 + of fun _ _ => c) (of fun _ _ => c * n) (of fun _ _ => c * n)
      (of fun _ _ => c * n * n) with hM
  set B : Matrix ({v // v ≠ v₀} ⊕ Unit) (E ⊕ Unit) ℝ :=
    fromBlocks N (of fun _ _ => Real.sqrt c) 0 (of fun _ _ => Real.sqrt c * n) with hB
  have hcnn : 0 ≤ c := (div_pos ha0 hn0).le
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hcnn
  have hMB : M = B * Bᴴ := by
    have hBt : Bᴴ = Bᵀ := by
      ext i j; simp [conjTranspose_apply]
    rw [hBt, hB, fromBlocks_transpose, fromBlocks_multiply, hM]
    congr 1
    · ext i j
      simp [Matrix.mul_apply, hL0, hs]
    · ext i j
      simp [Matrix.mul_apply, ← mul_assoc, hs]
    · ext i j
      simp [Matrix.mul_apply, mul_right_comm _ (n : ℝ), hs]
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Matrix.transpose_apply,
        Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add, Finset.univ_unique,
        Finset.sum_singleton]
      linear_combination (-(n : ℝ) * n) * hs
  -- `L + c J`, on all the vertices
  set F : Matrix ({v // v ≠ v₀} ⊕ Unit) (E ⊕ Unit) ℝ :=
    fromBlocks N (of fun _ _ => Real.sqrt c) (of fun _ e => inc G v₀ e) (of fun _ _ => Real.sqrt c)
    with hF
  set U : Matrix ({v // v ≠ v₀} ⊕ Unit) ({v // v ≠ v₀} ⊕ Unit) ℝ :=
    fromBlocks 1 0 (of fun _ _ => -1) 1 with hU
  have hcol : ∀ e, ∑ i : {v // v ≠ v₀}, N i e = -inc G v₀ e := by
    intro e
    have h := sum_inc hG e
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v₀),
      Finset.sum_subtype (Finset.univ.erase v₀) (p := fun v => v ≠ v₀) (fun x => by simp)] at h
    exact eq_neg_of_add_eq_zero_left h
  have hUB : F = U * B := by
    rw [hF, hU, hB, fromBlocks_multiply]
    congr 1
    · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · ext i e
      simp [Matrix.mul_apply, hcol]
    · ext i j
      simp only [Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, neg_one_mul,
        Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, hk, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  have hUdet : U.det = 1 := by
    rw [hU, det_fromBlocks_zero₁₂, det_one, det_one, mul_one]
  have hpsd : (F * Fᴴ).PosSemidef := posSemidef_self_mul_conjTranspose F
  have hFdet : (F * Fᴴ).det = M.det := by
    rw [hMB, hUB, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U B, det_mul, det_mul,
      det_conjTranspose, hUdet]
    simp
  -- its determinant
  have hdet : M.det = c * n * n * (tau G : ℝ) := by
    have hd0 : c * n * n ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hn0.ne') hn0.ne'
    have : Invertible (of fun _ _ => c * n * n : Matrix Unit Unit ℝ) :=
      Matrix.invertibleOfIsUnitDet _ (by
        rw [det_unique]; exact isUnit_iff_ne_zero.2 hd0)
    rw [hM, det_fromBlocks₂₂, det_unique]
    have hinv : ⅟(of fun _ _ => c * n * n : Matrix Unit Unit ℝ)
        = of fun _ _ => (c * n * n)⁻¹ := by
      refine invOf_eq_right_inv ?_
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
      rw [mul_inv_cancel₀ hd0, Subsingleton.elim i j, Matrix.one_apply_eq]
    have hS : L0 + (of fun _ _ => c) -
        (of fun _ _ => c * n : Matrix {v // v ≠ v₀} Unit ℝ) *
          ⅟(of fun _ _ => c * n * n : Matrix Unit Unit ℝ) *
          (of fun _ _ => c * n : Matrix Unit {v // v ≠ v₀} ℝ) = L0 := by
      rw [hinv]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Finset.univ_unique, Finset.sum_singleton]
      field_simp
      ring
    rw [hS, hL0, hN, det_eq_tau hG v₀]
    rfl
  -- its trace
  have htr : (F * Fᴴ).trace = n * a := by
    have h1 : ∀ e, (∑ i : {v // v ≠ v₀}, N i e * N i e) + inc G v₀ e * inc G v₀ e = 2 := by
      intro e
      rw [← sum_inc_sq hG e, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v₀),
        Finset.sum_subtype (Finset.univ.erase v₀) (p := fun v => v ≠ v₀) (fun x => by simp)]
      rfl
    have h2 : (F * Fᴴ).trace = ∑ x, ∑ y, F y x * F y x := by
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.mul_apply]
    rw [h2, Fintype.sum_sum_type]
    have h3 : ∀ e : E, ∑ y, F y (.inl e) * F y (.inl e) = 2 := by
      intro e
      rw [Fintype.sum_sum_type]
      simpa [hF] using h1 e
    have h4 : ∑ y, F y (.inr ()) * F y (.inr ()) = n * c := by
      rw [Fintype.sum_sum_type]
      simp only [hF, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.of_apply, hs,
        Finset.sum_const, Finset.card_univ, hk, Fintype.card_unit, one_smul, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun e _ => h3 e,
      Fintype.sum_unique (fun u : Unit => ∑ y, F y (.inr u) * F y (.inr u))]
    change _ + ∑ y, F y (.inr ()) * F y (.inr ()) = _
    rw [h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hmdef, hc, ha]
    field_simp
    ring
  have hcard : Fintype.card ({v // v ≠ v₀} ⊕ Unit) = n := by
    rw [Fintype.card_sum, Fintype.card_unit, hk]
    omega
  have h := det_le_trace_div_pow hpsd
  rw [hcard, htr, mul_div_cancel_left₀ a hn0.ne', hFdet, hdet] at h
  have h2 : c * n * n * (tau G : ℝ) = a * n * tau G := by
    rw [hc, div_mul_cancel₀ a hn0.ne']
  have h3 : a ^ n = a * a ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [h2, h3, mul_assoc] at h
  have h4 := le_of_mul_le_mul_left h ha0
  rw [hn']
  change (tau G : ℝ) ≤ 1 / (n : ℝ) * a ^ (n - 1)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hn0, mul_comm]
  exact h4

/-! ### The two counting bounds -/

/-- **Counting bounds**: `τ(G) ≤ C(m, n - 1)` and `τ(G) ≤ (2m/(n - 1))^(n - 1) / n`. -/
theorem counting_bounds [Finite V] [Fintype E] {G : E → Sym2 V} (hG : Loopless G)
    (hc : Conn G) (hn : 2 ≤ Nat.card V) :
    tau G ≤ (Fintype.card E).choose (Nat.card V - 1) ∧
      (tau G : ℝ) ≤ 1 / Nat.card V *
        (2 * Fintype.card E / (Nat.card V - 1)) ^ (Nat.card V - 1) := by
  classical
  refine ⟨tau_le_choose G, ?_⟩
  have := Fintype.ofFinite V
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  rw [Nat.card_eq_fintype_card] at hn ⊢
  refine count_bound_aux hG hn (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  have : IsEmpty E := Fintype.card_eq_zero_iff.1 h0
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hn
  exact hab (hc.2 (fun v => v = b) (fun e => isEmptyElim e) b a rfl)

/-! ### A fixed skeleton -/

/-- The multigraph on the skeleton `S` in which the edge `e` has `μ e` copies. -/
def blow (S : E → Sym2 V) (μ : E → ℕ) : (Σ e, Fin (μ e)) → Sym2 V := fun p => S p.1

theorem Loopless.blow {S : E → Sym2 V} (h : Loopless S) (μ : E → ℕ) : Loopless (blow S μ) :=
  fun p => h p.1

/-- `τ(G) = ∑_T ∏_{f ∈ T} μ_f`, over the spanning trees `T` of the skeleton. -/
theorem tau_blow [Finite V] [Fintype E] {S : E → Sym2 V} (hS : Loopless S) (μ : E → ℕ) :
    tau (blow S μ) = ∑ T ∈ trees S, ∏ e ∈ T, μ e := by
  classical
  have := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with h | ⟨⟨v₀⟩⟩
  · have e1 : trees (blow S μ) = ∅ := Finset.eq_empty_of_forall_notMem fun T hT =>
      h.elim (Classical.choice (mem_trees.1 hT).nonempty_vert)
    have e2 : trees S = ∅ := Finset.eq_empty_of_forall_notMem fun T hT =>
      h.elim (Classical.choice (mem_trees.1 hT).nonempty_vert)
    rw [tau, e1, e2, Finset.card_empty, Finset.sum_empty]
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  let : LinearOrder (Σ e, Fin (μ e)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h1 := det_eq_tau (hS.blow μ) v₀
  have h2 := det_weighted_eq_sum_trees hS v₀ fun e => (μ e : ℝ)
  have hM : incR (blow S μ) v₀ * (incR (blow S μ) v₀)ᵀ
      = incR S v₀ * diagonal (fun e => (μ e : ℝ)) * (incR S v₀)ᵀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    change ∑ _k : Fin (μ e), incR S v₀ i e * incR S v₀ j e = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hM, h2] at h1
  exact_mod_cast h1.symm

/-- The largest product of `k` integers `≥ 1` with sum at most `k + r`. -/
def maxProd (k r : ℕ) : ℕ :=
  ((k + r) / k) ^ (k - (k + r) % k) * ((k + r) / k + 1) ^ ((k + r) % k)

theorem mul_pow_le_of_add_eq (q : ℕ) (hq : 0 < q) (d a : ℕ) (h : a + d = q) :
    (a : ℝ) * (((q : ℝ) + 1) / q) ^ d ≤ q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  induction d generalizing a with
  | zero => simp [← h]
  | succ d ih =>
    have h1 : (a : ℝ) * (((q : ℝ) + 1) / q) ≤ ((a + 1 : ℕ) : ℝ) := by
      have h2 : (a : ℝ) ≤ q := by exact_mod_cast (by omega : a ≤ q)
      rw [mul_div_assoc', div_le_iff₀ hq']
      push_cast
      nlinarith
    rw [pow_succ', ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (ih (a + 1) (by omega))

/-- Tangent-line inequality for integers: `a q^q (q+1)^... ` in the form `a x^q ≤ q x^a`,
`x = (q+1)/q`. -/
theorem mul_pow_le_mul_pow (q a : ℕ) (hq : 0 < q) :
    (a : ℝ) * (((q : ℝ) + 1) / q) ^ q ≤ q * (((q : ℝ) + 1) / q) ^ a := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℝ := ((q : ℝ) + 1) / q with hx
  have hx0 : 0 ≤ x := by positivity
  rcases le_total a q with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have := mul_pow_le_of_add_eq q hq d a hd.symm
    rw [← hx] at this
    have e1 : x ^ q = x ^ d * x ^ a := by rw [← pow_add, Nat.add_comm, ← hd]
    rw [e1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hx0 _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / q by
      have : (0 : ℝ) ≤ 1 / q := by positivity
      linarith) d
    have hxq : 1 + 1 / (q : ℝ) = x := by rw [hx]; field_simp
    rw [hxq] at hb
    have e1 : ((q + d : ℕ) : ℝ) = q * (1 + d * (1 / q)) := by push_cast; field_simp
    rw [e1, pow_add, mul_assoc, mul_comm (x ^ q)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (pow_nonneg hx0 _)) hq'.le

theorem prod_le_maxProd {ι : Type*} (T : Finset ι) (f : ι → ℕ) (r : ℕ)
    (hsum : ∑ i ∈ T, f i ≤ T.card + r) : ∏ i ∈ T, f i ≤ maxProd T.card r := by
  unfold maxProd
  set k := T.card with hk
  set q := (k + r) / k with hq
  set s := (k + r) % k with hs
  rcases Nat.eq_zero_or_pos k with h0 | hk0
  · have : T = ∅ := Finset.card_eq_zero.1 h0
    have hq0 : k - s = 0 := by omega
    rw [this, Finset.prod_empty, hq0, pow_zero, one_mul]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hq0 : 0 < q := Nat.div_pos (by omega) hk0
  have hsk : s < k := Nat.mod_lt _ hk0
  have hdiv : k * q + s = k + r := Nat.div_add_mod _ _
  set x : ℝ := ((q : ℝ) + 1) / q with hx
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hq']; linarith
  have hx0 : 0 < x := by linarith
  have h1 : ∏ i ∈ T, ((f i : ℝ) * x ^ q) ≤ ∏ i ∈ T, ((q : ℝ) * x ^ f i) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => mul_pow_le_mul_pow q (f i) hq0
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, ← hk, ← pow_mul] at h1
  have h2 : x ^ (∑ i ∈ T, f i) ≤ x ^ (q * k) * x ^ s := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hx1 (by rw [Nat.mul_comm q k, hdiv]; exact hsum)
  have h3 : (∏ i ∈ T, (f i : ℝ)) * x ^ (q * k) ≤ ((q : ℝ) ^ k * x ^ s) * x ^ (q * k) := by
    refine h1.trans ?_
    rw [mul_assoc, mul_comm (x ^ s)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 := le_of_mul_le_mul_right h3 (pow_pos hx0 _)
  have h5 : (q : ℝ) ^ k * x ^ s = (q : ℝ) ^ (k - s) * ((q : ℝ) + 1) ^ s := by
    have : (q : ℝ) ^ k = (q : ℝ) ^ (k - s) * (q : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsk.le]
    rw [this, mul_assoc, ← mul_pow, hx, mul_div_cancel₀ _ hq'.ne']
  rw [h5] at h4
  exact_mod_cast h4

/-- The bound `maxProd k r` is attained. -/
theorem exists_prod_eq_maxProd (k r : ℕ) (hk : 0 < k) :
    ∃ f : Fin k → ℕ, (∀ i, 1 ≤ f i) ∧ ∑ i, f i = k + r ∧ ∏ i, f i = maxProd k r := by
  unfold maxProd
  set q := (k + r) / k with hq
  set s := (k + r) % k with hs
  have hq0 : 0 < q := Nat.div_pos (by omega) hk
  have hsk : s < k := Nat.mod_lt _ hk
  have hdiv : k * q + s = k + r := Nat.div_add_mod _ _
  have hcard : (Finset.univ.filter fun i : Fin k => (i : ℕ) < s).card = s := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hsk.le]
  have hcard' : (Finset.univ.filter fun i : Fin k => ¬ (i : ℕ) < s).card = k - s := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin k => (i : ℕ) < s)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨fun i => if (i : ℕ) < s then q + 1 else q, fun i => by dsimp only; split_ifs <;> omega, ?_, ?_⟩
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard, hcard', smul_eq_mul,
      smul_eq_mul, ← hdiv]
    have : s * q + (k - s) * q = k * q := by rw [← Nat.add_mul, Nat.add_sub_cancel' hsk.le]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard, hcard', Nat.mul_comm]

/-- Monotonicity of `bᵀ A⁻¹ b` for positive definite `A`. -/
theorem dotProduct_inv_anti {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) (b : n → ℝ) : b ⬝ᵥ (B⁻¹ *ᵥ b) ≤ b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  have hB : B.PosDef := by
    have := hA.add_posSemidef hAB
    rwa [add_sub_cancel] at this
  set y := B⁻¹ *ᵥ b with hy
  set z := A⁻¹ *ᵥ b with hz
  have hAz : A *ᵥ z = b := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), one_mulVec]
  have hBy : B *ᵥ y = b := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), one_mulVec]
  have hsymm : z ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ b := by
    have hT : Aᵀ = A := by
      have := hA.isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, hAz, dotProduct_comm]
  have h1 := hA.posSemidef.dotProduct_mulVec_nonneg (y - z)
  have h2 := hAB.dotProduct_mulVec_nonneg y
  rw [star_trivial] at h1 h2
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAz, hsymm] at h1
  rw [sub_mulVec, dotProduct_sub, hBy] at h2
  rw [dotProduct_comm b y, dotProduct_comm b z]
  linarith

private theorem skeleton_resistance_aux [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    [LinearOrder E] {S : E → Sym2 V} (hS : Loopless S) (v₀ : V) (μ : E → ℕ) (hμ : ∀ e, 1 ≤ μ e)
    (hpos : 0 < tau S) :
    ∑ T ∈ trees S, ∏ e ∈ T, (μ e : ℝ) ≤ tau S * ∏ f, (1 + ((μ f : ℝ) - 1) *
      (((trees S).filter (f ∈ ·)).card / tau S)) := by
  set N := incR S v₀ with hN
  set L : (E → ℝ) → Matrix {v // v ≠ v₀} {v // v ≠ v₀} ℝ := fun w => N * diagonal w * Nᵀ with hL
  have hF : ∀ w, (L w).det = ∑ T ∈ trees S, ∏ e ∈ T, w e := fun w =>
    det_weighted_eq_sum_trees hS v₀ w
  have hτ : (0 : ℝ) < tau S := by exact_mod_cast hpos
  have hL1 : L 1 = N * Nᵀ := by
    simp only [hL]
    rw [show diagonal (1 : E → ℝ) = 1 from diagonal_one, Matrix.mul_one]
  have hdet1 : (L 1).det = tau S := by rw [hL1, hN, det_eq_tau hS v₀]
  have hPD1 : (L 1).PosDef := by
    have hpsd : (L 1).PosSemidef := by
      have := posSemidef_self_mul_conjTranspose N
      rwa [conjTranspose_eq_transpose_of_trivial, ← hL1] at this
    refine hpsd.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_))
    rw [hdet1]; exact hτ.ne'
  have hdiff : ∀ w : E → ℝ, (∀ e, 1 ≤ w e) → (L w - L 1).PosSemidef := by
    intro w hw
    have h1 : L w - L 1 = N * diagonal (fun e => w e - 1) * Nᵀ := by
      simp only [hL]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      rfl
    have h2 := (PosSemidef.diagonal (d := fun e => w e - 1)
      (fun e => sub_nonneg.2 (hw e))).mul_mul_conjTranspose_same N
    rwa [conjTranspose_eq_transpose_of_trivial, ← h1] at h2
  have hPD : ∀ w : E → ℝ, (∀ e, 1 ≤ w e) → (L w).PosDef := by
    intro w hw
    have := hPD1.add_posSemidef (hdiff w hw)
    rwa [add_sub_cancel] at this
  -- adding `t` to the weight of `f`
  have hstep : ∀ (w : E → ℝ), (∀ e, 1 ≤ w e) → ∀ f (t : ℝ),
      (L (Function.update w f (w f + t))).det
        = (L w).det * (1 + t * ((fun i => N i f) ⬝ᵥ ((L w)⁻¹ *ᵥ fun i => N i f))) := by
    intro w hw f t
    set b : {v // v ≠ v₀} → ℝ := fun i => N i f with hb
    have h1 : L (Function.update w f (w f + t))
        = L w + replicateCol Unit (t • b) * replicateRow Unit b := by
      ext i j
      simp only [hL, Matrix.add_apply, Matrix.mul_apply (M := replicateCol Unit (t • b)),
        Finset.univ_unique, Finset.sum_singleton, replicateCol_apply, replicateRow_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      have h2 : ∀ e, N i e * Function.update w f (w f + t) e * N j e
          = N i e * w e * N j e + if e = f then t * b i * b j else 0 := by
        intro e
        rcases eq_or_ne e f with rfl | he
        · rw [Function.update_self, ite_eq_left rfl]; simp only [hb]; ring
        · rw [Function.update_of_ne he, ite_eq_right he, add_zero]
      rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hu : IsUnit (L w).det := (isUnit_iff_isUnit_det _).1 (hPD w hw).isUnit
    rw [h1, det_add_replicateCol_mul_replicateRow hu]
    congr 1
    rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc,
      ← replicateCol_mulVec, mulVec_smul]
    congr 1
    simp [Matrix.mul_apply, dotProduct, Finset.mul_sum, mul_left_comm]
  have hR : ∀ f, (fun i => N i f) ⬝ᵥ ((L 1)⁻¹ *ᵥ fun i => N i f)
      = ((trees S).filter (f ∈ ·)).card / tau S := by
    intro f
    have h1 := hstep 1 (fun _ => le_refl _) f 1
    rw [hdet1, one_mul, hF] at h1
    have h2 : ∑ T ∈ trees S, ∏ e ∈ T, Function.update (1 : E → ℝ) f ((1 : E → ℝ) f + 1) e
        = tau S + ((trees S).filter (f ∈ ·)).card := by
      have h3 : ∀ T : Finset E, ∏ e ∈ T, Function.update (1 : E → ℝ) f ((1 : E → ℝ) f + 1) e
          = 1 + if f ∈ T then 1 else 0 := by
        intro T
        have h4 : ∀ e, Function.update (1 : E → ℝ) f ((1 : E → ℝ) f + 1) e
            = if e = f then 2 else 1 := by
          intro e
          rw [Function.update_apply]
          split_ifs
          · norm_num
          · rfl
        rw [Finset.prod_congr rfl fun e _ => h4 e, Finset.prod_ite_eq']
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun T _ => h3 T, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_boole, nsmul_eq_mul, mul_one]
      rfl
    rw [h2] at h1
    rw [eq_div_iff hτ.ne']
    linear_combination -h1
  have hind : ∀ F : Finset E, (L fun e => if e ∈ F then (μ e : ℝ) else 1).det
      ≤ tau S * ∏ f ∈ F, (1 + ((μ f : ℝ) - 1) * (((trees S).filter (f ∈ ·)).card / tau S)) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, Finset.prod_empty, mul_one]
      exact hdet1.le
    | insert f F hf ih =>
      set w : E → ℝ := fun e => if e ∈ F then (μ e : ℝ) else 1 with hw
      have hw1 : ∀ e, 1 ≤ w e := by
        intro e
        simp only [hw]
        split_ifs
        · exact_mod_cast hμ e
        · exact le_refl _
      have hup : (fun e => if e ∈ insert f F then (μ e : ℝ) else 1)
          = Function.update w f (w f + ((μ f : ℝ) - 1)) := by
        funext e
        rcases eq_or_ne e f with rfl | he
        · simp [hw, hf]
        · rw [Function.update_of_ne he]
          simp [hw, he]
      have ht : (0 : ℝ) ≤ (μ f : ℝ) - 1 := by
        have : (1 : ℝ) ≤ μ f := by exact_mod_cast hμ f
        linarith
      have hq : (fun i => N i f) ⬝ᵥ ((L w)⁻¹ *ᵥ fun i => N i f)
          ≤ ((trees S).filter (f ∈ ·)).card / tau S :=
        hR f ▸ dotProduct_inv_anti hPD1 (hdiff w hw1) _
      have h0 : 0 ≤ (L w).det := (hPD w hw1).det_pos.le
      rw [hup, hstep w hw1, Finset.prod_insert hf,
        mul_comm (1 + ((μ f : ℝ) - 1) * _), ← mul_assoc]
      exact mul_le_mul ih (by
        have := mul_le_mul_of_nonneg_left hq ht
        linarith) (by
        have h5 : 0 ≤ (fun i => N i f) ⬝ᵥ ((L w)⁻¹ *ᵥ fun i => N i f) := by
          have := (hPD w hw1).inv.posSemidef.dotProduct_mulVec_nonneg fun i => N i f
          rwa [star_trivial] at this
        have := mul_nonneg ht h5
        linarith) (h0.trans ih)
  have := hind Finset.univ
  simp only [Finset.mem_univ, ite_true] at this
  rwa [hF] at this

/-- **Bounds on a fixed skeleton.** Let `G` be the multigraph on the skeleton `S` with
multiplicities `μ_f = 1 + x_f`, `r = ∑ x_f`, `n` the number of vertices and `N_f` the number of
spanning trees of `S` through `f`. Then `τ(G) ≤ τ(S) P(n-1, r)` and
`τ(G) ≤ τ(S) ∏_f (1 + x_f N_f / τ(S))`. -/
theorem skeleton_bounds [Finite V] [Fintype E] [DecidableEq E] {S : E → Sym2 V}
    (hS : Loopless S) (μ : E → ℕ) (hμ : ∀ e, 1 ≤ μ e) {r : ℕ} (hr : ∑ e, (μ e - 1) = r) :
    tau (blow S μ) ≤ tau S * maxProd (Nat.card V - 1) r ∧
      (tau (blow S μ) : ℝ) ≤ tau S * ∏ f, (1 + ((μ f : ℝ) - 1) *
        (((trees S).filter (f ∈ ·)).card / tau S)) := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rw [tau_blow hS, tau, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun T hT => ?_
    have h1 := (mem_trees.1 hT).1
    rw [show Nat.card V - 1 = T.card by omega]
    refine prod_le_maxProd T μ r ?_
    have h2 : ∑ e ∈ T, μ e = ∑ e ∈ T, (μ e - 1) + T.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => (Nat.sub_add_cancel (hμ e)).symm
    have h3 : ∑ e ∈ T, (μ e - 1) ≤ r :=
      hr ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    omega
  · have hsum : (tau (blow S μ) : ℝ) = ∑ T ∈ trees S, ∏ e ∈ T, (μ e : ℝ) := by
      rw [tau_blow hS]; push_cast; rfl
    rcases Nat.eq_zero_or_pos (tau S) with h0 | hpos
    · have : trees S = ∅ := Finset.card_eq_zero.1 h0
      simp [hsum, h0, this]
    obtain ⟨T, hT⟩ := Finset.card_pos.1 hpos
    obtain ⟨v₀⟩ := (mem_trees.1 hT).nonempty_vert
    let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    let : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
    rw [hsum]
    exact skeleton_resistance_aux hS v₀ μ hμ hpos

end Multitree
