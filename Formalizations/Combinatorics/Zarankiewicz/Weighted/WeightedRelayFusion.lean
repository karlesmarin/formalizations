/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Relay inequality and star fusion for weighted displays

Two pieces of linear algebra used in the Gram paths of weighted second-order Zarankiewicz displays.
The relay inequality: a two-edge block `[[c, c l - p], [c l - p, c l²]]` with `c > 0`, `l ≠ 0` is
positive semidefinite exactly when `|p| ≤ 2 c |l|` and `p l ≥ 0`, and lowering its last diagonal
entry by `p (2 c l - p) / c` leaves a PSD block of rank one. Star fusion: for a star with two
leaves, weights `c, d > 0` and ratios `l, m` with `l ≠ 0`, the path
`S(t) = (1 - t)(c aaᵀ + d bbᵀ) + t vvᵀ / L` is PSD for `0 ≤ t ≤ 1`, has rank two for `t < 1` and
rank one at `t = 1`, and its deficit `S(0) - S(t)` is `t c d / L` times the outer square of
`(m, -l, 0)`, a PSD matrix supported on the leaves, of rank one for `t > 0`.

## Main results

* `WeightedRelayFusion.relay_capacity`: `p (2 c l - p) ≥ 0` iff `|p| ≤ 2 c |l|` and `p l ≥ 0` (for `c > 0`, `l ≠ 0`)
* `WeightedRelayFusion.relay_certificate`: the relay block is PSD iff the signed capacity holds; the paid block is PSD of rank one
* `WeightedRelayFusion.starMatrix_psd`: the star-fusion path `S(t)` is PSD for `0 ≤ t ≤ 1`
* `WeightedRelayFusion.starMatrix_rank_two`: `S(t)` has rank two for `t < 1`
* `WeightedRelayFusion.starMatrix_rank_endpoint`: `S(1)` has rank one
* `WeightedRelayFusion.starMatrix_deficit`: `S(0) - S(t) = (t c d / L) wwᵀ` with `w = (m, -l, 0)`
* `WeightedRelayFusion.starMatrix_deficit_psd`: the deficit is PSD for `t ≥ 0`
* `WeightedRelayFusion.starMatrix_deficit_rank`: the deficit has rank one for `t > 0`

## References

* C. Marín, *Weighted displays in the 5×4 second-order Zarankiewicz problem*, Zenodo (2026), doi:10.5281/zenodo.24889243.
-/

@[expose] public section

noncomputable section

namespace WeightedRelayFusion

def relayQ (c l p x y : ℝ) : ℝ :=
  c*x^2 + 2*(c*l-p)*x*y + c*l^2*y^2

theorem relay_complete_square (c l p x y : ℝ) :
    c * relayQ c l p x y =
      (c*x+(c*l-p)*y)^2 + p*(2*c*l-p)*y^2 := by
  unfold relayQ
  ring

/-- Positive semidefiniteness, stated as nonnegativity of the quadratic form. -/
theorem relay_nonnegative_iff (c l p : ℝ) (hc : 0 < c) :
    (∀ x y : ℝ, 0 ≤ relayQ c l p x y) ↔ 0 ≤ p*(2*c*l-p) := by
  constructor
  · intro h
    have hn := h (-(c*l-p)/c) 1
    have he := relay_complete_square c l p (-(c*l-p)/c) 1
    have hz : c*(-(c*l-p)/c)+(c*l-p)*1 = 0 := by
      field_simp
      ring
    rw [hz] at he
    norm_num at he hn
    nlinarith [mul_nonneg hc.le hn]
  · intro hp x y
    have he := relay_complete_square c l p x y
    have hs := sq_nonneg (c*x+(c*l-p)*y)
    have ht := mul_nonneg hp (sq_nonneg y)
    nlinarith

/-- The paid relay is exactly one square. -/
theorem relay_paid (c l p x y : ℝ) (hc : c ≠ 0) :
    c*x^2 + 2*(c*l-p)*x*y +
      (c*l^2-p*(2*c*l-p)/c)*y^2 =
      (c*x+(c*l-p)*y)^2/c := by
  field_simp
  ring

theorem relay_endpoint (c l x y : ℝ) :
    relayQ c l (2*c*l) x y = c*(x-l*y)^2 := by
  unfold relayQ
  ring

/-- The sign constraint is essential: an absolute capacity alone is insufficient. -/
theorem relay_capacity (c l p : ℝ) (hc : 0 < c) (hl0 : l ≠ 0) :
    0 ≤ p*(2*c*l-p) ↔ |p| ≤ 2*c*|l| ∧ 0 ≤ p*l := by
  constructor
  · intro h
    rcases mul_nonneg_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hcl : 0 ≤ c*l := by linarith
      have hl := nonneg_of_mul_nonneg_right hcl hc
      rw [abs_of_nonneg hp, abs_of_nonneg hl]
      exact ⟨by linarith, mul_nonneg hp hl⟩
    · have hcl : c*l ≤ 0 := by linarith
      have hl := nonpos_of_mul_nonpos_right hcl hc
      rw [abs_of_nonpos hp, abs_of_nonpos hl]
      exact ⟨by nlinarith, mul_nonneg_of_nonpos_of_nonpos hp hl⟩
  · rintro ⟨habs, hsign⟩
    rcases lt_or_gt_of_ne hl0 with hl | hl
    · have hp := nonpos_of_mul_nonneg_left hsign hl
      rw [abs_of_nonpos hp, abs_of_neg hl] at habs
      exact mul_nonneg_of_nonpos_of_nonpos hp (by nlinarith)
    · have hp := nonneg_of_mul_nonneg_left hsign hl
      rw [abs_of_nonneg hp, abs_of_pos hl] at habs
      exact mul_nonneg hp (by linarith)

def total (c d l m : ℝ) := c*l^2+d*m^2

theorem total_pos (c d l m : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hl : l ≠ 0) : 0 < total c d l m := by
  unfold total
  have hl2 : 0 < l^2 := sq_pos_of_ne_zero hl
  positivity

def starQ (c d l m t x y z : ℝ) : ℝ :=
  (1-t)*(c*(x+l*z)^2+d*(y+m*z)^2) +
    t / total c d l m * (c*l*(x+l*z)+d*m*(y+m*z))^2

theorem star_nonnegative (c d l m t x y z : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hL : 0 < total c d l m)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ starQ c d l m t x y z := by
  unfold starQ
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht1
  positivity

/-- Exact deficit; this contains the cancellation of the centre coordinate. -/
theorem star_deficit (c d l m t x y z : ℝ) (hL : total c d l m ≠ 0) :
    c*(x+l*z)^2+d*(y+m*z)^2 - starQ c d l m t x y z =
      t*c*d / total c d l m * (m*x-l*y)^2 := by
  unfold starQ
  field_simp
  unfold total
  ring

theorem star_endpoint (c d l m x y z : ℝ) :
    starQ c d l m 1 x y z =
      (c*l*(x+l*z)+d*m*(y+m*z))^2 / total c d l m := by
  unfold starQ
  ring

theorem leaf_minor (c d l m t : ℝ) (hL : total c d l m ≠ 0) :
    (c-t*c*d*m^2/total c d l m)*(d-t*c*d*l^2/total c d l m) -
      (t*c*d*l*m/total c d l m)^2 = c*d*(1-t) := by
  field_simp
  unfold total
  ring

section MatrixForm
variable {ι : Type*} [Fintype ι]

def outer (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.vecMulVec v v

theorem outer_psd (v : ι → ℝ) : (outer v).PosSemidef := by
  simpa [outer] using Matrix.posSemidef_vecMulVec_self_star v

/-- The full matrix version of the convex fusion is PSD. -/
theorem fusion_psd (a b v : ι → ℝ) (c d L t : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hL : 0 < L) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1-t) • (c • outer a + d • outer b) + (t/L) • outer v).PosSemidef := by
  exact (((outer_psd a).smul hc).add ((outer_psd b).smul hd)).smul
    (sub_nonneg.mpr ht1) |>.add ((outer_psd v).smul (div_nonneg ht hL.le))

theorem outer_rank_le_one (v : ι → ℝ) : (outer v).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le v v

/-- A nonzero entry certifies a positive matrix rank via its one-by-one minor. -/
theorem rank_pos_of_entry (A : Matrix ι ι ℝ) (i j : ι) (hij : A i j ≠ 0) :
    1 ≤ A.rank := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := A.submatrix (fun _ => i) (fun _ => j)
  have hd : B.det ≠ 0 := by simpa [B, Matrix.det_fin_one] using hij
  have hr := Matrix.rank_of_det_ne_zero hd
  have hs := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  change B.rank ≤ A.rank at hs
  simpa [hr] using hs

theorem outer_rank_one (v : ι → ℝ) (i : ι) (hi : v i ≠ 0) :
    (outer v).rank = 1 := by
  apply Nat.le_antisymm (outer_rank_le_one v)
  apply rank_pos_of_entry (outer v) i i
  exact mul_ne_zero hi hi

end MatrixForm

open Matrix

def relayMatrix (c l p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, c*l-p; c*l-p, c*l^2]

def paidMatrix (c l p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, c*l-p; c*l-p, c*l^2-p*(2*c*l-p)/c]

theorem relayMatrix_hermitian (c l p : ℝ) : (relayMatrix c l p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [relayMatrix, Matrix.conjTranspose_apply]

theorem relayMatrix_eval (c l p : ℝ) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (relayMatrix c l p *ᵥ v) = relayQ c l p (v 0) (v 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, relayMatrix, relayQ]
  ring

theorem relayMatrix_psd_iff (c l p : ℝ) (hc : 0 < c) :
    (relayMatrix c l p).PosSemidef ↔ 0 ≤ p*(2*c*l-p) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    apply (relay_nonnegative_iff c l p hc).1
    intro x y
    have hv := h.2 ![x,y]
    rw [relayMatrix_eval] at hv
    exact hv
  · intro h
    refine ⟨relayMatrix_hermitian c l p, fun v => ?_⟩
    rw [relayMatrix_eval]
    exact (relay_nonnegative_iff c l p hc).2 h (v 0) (v 1)

theorem paidMatrix_outer (c l p : ℝ) (hc : c ≠ 0) :
    paidMatrix c l p = (1/c) • outer ![c,c*l-p] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paidMatrix, outer] <;> field_simp
  ring

theorem paidMatrix_psd_rank (c l p : ℝ) (hc : 0 < c) :
    (paidMatrix c l p).PosSemidef ∧ (paidMatrix c l p).rank = 1 := by
  rw [paidMatrix_outer c l p hc.ne']
  constructor
  · exact (outer_psd _).smul (by positivity)
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (one_div_ne_zero hc.ne'))]
    exact outer_rank_one ![c,c*l-p] 0 hc.ne'

/-- Full relay statement, including the signed capacity and the rank of the paid block. -/
theorem relay_certificate (c l p : ℝ) (hc : 0 < c) (hl : l ≠ 0) :
    ((relayMatrix c l p).PosSemidef ↔ |p| ≤ 2*c*|l| ∧ 0 ≤ p*l) ∧
    (paidMatrix c l p).PosSemidef ∧ (paidMatrix c l p).rank = 1 := by
  exact ⟨(relayMatrix_psd_iff c l p hc).trans (relay_capacity c l p hc hl),
    paidMatrix_psd_rank c l p hc⟩

def starMatrix (c d l m t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1-t) • (c • outer ![1,0,l] + d • outer ![0,1,m]) +
    (t / total c d l m) • outer ![c*l,d*m,total c d l m]

def starBasis (l m : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := !![1,0; 0,1; l,m]

def starLeaves (c d l m t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c-t*c*d*m^2/total c d l m, t*c*d*l*m/total c d l m;
     t*c*d*l*m/total c d l m, d-t*c*d*l^2/total c d l m]

/-- Star fusion: the convex combination `S(t)` of the two leaf squares and the fused square is PSD
for `0 ≤ t ≤ 1`. -/
theorem starMatrix_psd (c d l m t : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hl : l ≠ 0) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (starMatrix c d l m t).PosSemidef :=
  fusion_psd _ _ _ c d _ t hc.le hd.le (total_pos c d l m hc hd hl) ht ht1

theorem starMatrix_factor (c d l m t : ℝ) (hL : total c d l m ≠ 0) :
    starMatrix c d l m t = starBasis l m * starLeaves c d l m t * (starBasis l m)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starMatrix, starBasis, starLeaves, outer, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp <;> unfold total <;> ring

theorem starMatrix_rank_le_two (c d l m t : ℝ) (hL : total c d l m ≠ 0) :
    (starMatrix c d l m t).rank ≤ 2 := by
  rw [starMatrix_factor c d l m t hL]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))

theorem starMatrix_leaves (c d l m t : ℝ) (hL : total c d l m ≠ 0) :
    (starMatrix c d l m t).submatrix Fin.castSucc Fin.castSucc = starLeaves c d l m t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starMatrix, starLeaves, outer, Matrix.submatrix_apply] <;>
      field_simp <;> simp only [total] <;> ring

theorem starMatrix_leaf_det (c d l m t : ℝ) (hL : total c d l m ≠ 0) :
    ((starMatrix c d l m t).submatrix Fin.castSucc Fin.castSucc).det = c*d*(1-t) := by
  rw [starMatrix_leaves c d l m t hL]
  simpa [starLeaves, Matrix.det_fin_two, pow_two] using leaf_minor c d l m t hL

/-- Star fusion: `S(t)` has rank two for `t < 1` (its leaf minor is `c d (1 - t)`). -/
theorem starMatrix_rank_two (c d l m t : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hl : l ≠ 0) (ht : t < 1) : (starMatrix c d l m t).rank = 2 := by
  have hL := (total_pos c d l m hc hd hl).ne'
  have hdet : ((starMatrix c d l m t).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
    rw [starMatrix_leaf_det c d l m t hL]
    exact (mul_pos (mul_pos hc hd) (sub_pos.mpr ht)).ne'
  have hr := Matrix.rank_of_det_ne_zero hdet
  have hs := Matrix.rank_submatrix_le (starMatrix c d l m t)
    (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc : Fin 2 → Fin 3)
  apply Nat.le_antisymm (starMatrix_rank_le_two c d l m t hL)
  simpa [hr] using hs

/-- Star fusion: at the endpoint `t = 1` the matrix `S(1)` has rank one. -/
theorem starMatrix_rank_endpoint (c d l m : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hl : l ≠ 0) : (starMatrix c d l m 1).rank = 1 := by
  have hL := (total_pos c d l m hc hd hl).ne'
  simp only [starMatrix, sub_self, zero_smul, zero_add]
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (one_div_ne_zero hL))]
  exact outer_rank_one ![c*l,d*m,total c d l m] 2 hL

/-- Star fusion: the deficit `S(0) - S(t)` is `t c d / L` times the outer square of `(m, -l, 0)`,
supported on the two leaves. -/
theorem starMatrix_deficit (c d l m t : ℝ) (hL : total c d l m ≠ 0) :
    starMatrix c d l m 0 - starMatrix c d l m t =
      (t*c*d/total c d l m) • outer ![m,-l,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starMatrix, outer] <;> field_simp <;> (try dsimp only [total]) <;> ring

theorem starMatrix_deficit_psd (c d l m t : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hl : l ≠ 0) (ht : 0 ≤ t) :
    (starMatrix c d l m 0 - starMatrix c d l m t).PosSemidef := by
  have hL := total_pos c d l m hc hd hl
  rw [starMatrix_deficit c d l m t hL.ne']
  exact (outer_psd _).smul (by positivity)

theorem starMatrix_deficit_rank (c d l m t : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hl : l ≠ 0) (ht : 0 < t) :
    (starMatrix c d l m 0 - starMatrix c d l m t).rank = 1 := by
  have hL := total_pos c d l m hc hd hl
  rw [starMatrix_deficit c d l m t hL.ne']
  have hs : t*c*d/total c d l m ≠ 0 := (by positivity : 0 < t*c*d/total c d l m).ne'
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs)]
  exact outer_rank_one ![m,-l,0] 1 (neg_ne_zero.mpr hl)

theorem starMatrix_deficit_zero (c d l m : ℝ) :
    (starMatrix c d l m 0 - starMatrix c d l m 0).rank = 0 := by
  simp

example : |(-1 : ℝ)| ≤ 2 * 1 * |(1 : ℝ)| ∧
    ¬ (relayMatrix 1 1 (-1)).PosSemidef := by
  constructor
  · norm_num
  · rw [relayMatrix_psd_iff 1 1 (-1) (by norm_num)]
    norm_num

-- Positive controls and a false variant with the wrong capacity endpoint.
example : (∀ x y : ℝ, 0 ≤ relayQ 1 1 2 x y) :=
  (relay_nonnegative_iff 1 1 2 (by norm_num)).2 (by norm_num)

example : ¬ (∀ x y : ℝ, 0 ≤ relayQ 1 1 3 x y) := by
  intro h
  have := (relay_nonnegative_iff 1 1 3 (by norm_num)).1 h
  norm_num at this


end WeightedRelayFusion
