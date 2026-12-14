/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Envelope
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Selection of light columns by spectral separation

If the conservative operator has a gap g in the complement of its kernel, and the perturbation has
norm less than g/2, the band of masses up to that norm has exactly the starting nullity. The proof
uses indices of the Takagi columns, including degeneracies, and two comparisons of dimensions.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
noncomputable section
namespace GHUX.Envelope
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] 
variable {P L K : (E →L[ℂ] E)} {x y : E}
variable {M V G : E →L[ℂ] E} {q d : ℝ}
variable {ι : Type*} [Fintype ι]
variable {u w : OrthonormalBasis ι ℂ E} {m : ι → ℝ}
variable [DecidableEq ι] [FiniteDimensional ℂ E] [CompleteSpace E]
variable {J : E →ₛₗ[starRingEnd ℂ] E} {D : E →L[ℂ] E}
variable {g : ℝ}
open scoped BigOperators

omit [DecidableEq ι] [CompleteSpace E] [FiniteDimensional ℂ E] in
private theorem weighted {f t : ι → ℝ} (u : OrthonormalBasis ι ℂ E) (hx : x ≠ 0)
    (ht : ∀ i, u.repr x i ≠ 0 → f i < t i) :
    (∑ i, f i*‖u.repr x i‖^2) < ∑ i, t i*‖u.repr x i‖^2 := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hz : u.repr x i = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (ht i hz).le (sq_nonneg _)
  · have hh : ∃ i, u.repr x i ≠ 0 := by
      by_contra! h
      apply hx
      rw [← u.sum_repr x]
      simp [h]
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (ht i hi) (sq_pos_of_pos
      (norm_pos_iff.mpr hi))⟩

namespace Takagi

omit [DecidableEq ι] [FiniteDimensional ℂ E] in
theorem below (h : Takagi P M u w m J) (hg : 0 ≤ g) (hx : x ≠ 0)
    (hs : ∀ i, u.repr x i ≠ 0 → m i < g) : ‖M x‖ < g*‖x‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [singular_energy h.col,mul_pow,parseval u,Finset.mul_sum]
  exact weighted (f := fun i => m i ^ 2) (t := fun _ => g^2) u hx fun i hi =>
    pow_lt_pow_left₀ (hs i hi) (h.nonneg i) (by decide)

omit [DecidableEq ι] [FiniteDimensional ℂ E] in
theorem above (h : Takagi P M u w m J) (hg : 0 ≤ g) (hx : x ≠ 0)
    (hs : ∀ i, u.repr x i ≠ 0 → g < m i) : g*‖x‖ < ‖M x‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [singular_energy h.col,mul_pow,parseval u,Finset.mul_sum]
  exact weighted (f := fun _ => g^2) (t := fun i => m i ^ 2) u hx fun i hi =>
    pow_lt_pow_left₀ (hs i hi) hg (by decide)

theorem floor (h : Takagi P M u w m J) (hg : 0 ≤ g) (s : Finset ι)
    (hx : cut u s x = 0) (hs : ∀ i ∉ s, g ≤ m i) : g*‖x‖ ≤ ‖M x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [singular_energy h.col,mul_pow,parseval u,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ s
  · have hz := congrArg (fun z => u.repr z i) hx
    simp [cut_repr,hi] at hz
    simp [hz]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg (hs i hi) _) (sq_nonneg _)

end Takagi

def nullSpace (D : E →L[ℂ] E) : E →L[ℂ] E := D.toLinearMap.ker.starProjection

omit [FiniteDimensional ℂ E] in
theorem null_orthogonal (D : E →L[ℂ] E) : Projection (nullSpace D) where
  sym := (isSelfAdjoint_starProjection _).star_eq
  idem x := Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)

omit [FiniteDimensional ℂ E] in
theorem null_dim (D : E →L[ℂ] E) :
    dim (nullSpace D) = Module.finrank ℂ D.toLinearMap.ker := by
  change Module.finrank ℂ (D.toLinearMap.ker.starProjection.range) = _
  rw [Submodule.range_starProjection]

omit [FiniteDimensional ℂ E] in
theorem null_eq (D : E →L[ℂ] E) (x : E) : nullSpace D x = x ↔ D x = 0 :=
  Submodule.starProjection_eq_self_iff

omit [FiniteDimensional ℂ E] in
theorem null_zero (D : E →L[ℂ] E) (x : E) :
    nullSpace D x = 0 ↔ x ∈ D.toLinearMap.kerᗮ := by
  change x ∈ D.toLinearMap.ker.starProjection.ker ↔ _
  rw [Submodule.ker_starProjection]

theorem light_group (h : Takagi P (D+V) u w m J)
    (hd : Module.finrank ℂ D.toLinearMap.ker = dim P)
    (hg : ∀ x ∈ D.toLinearMap.kerᗮ, g*‖x‖ ≤ ‖D x‖) (hv : ‖V‖ < g/2) :
    ∃ s : Finset ι, s.card = dim P ∧
      (∀ i ∈ s, m i ≤ ‖V‖) ∧ (∀ i ∉ s, g-‖V‖ ≤ m i) := by
  let s := Finset.univ.filter fun i => m i ≤ ‖V‖
  let t := Finset.univ.filter fun i => m i < g-‖V‖
  have hs (i : ι) : i ∈ s ↔ m i ≤ ‖V‖ := by simp [s]
  have ht (i : ι) : i ∈ t ↔ m i < g-‖V‖ := by simp [t]
  have hst : s ⊆ t := fun i hi => (ht _).mpr ((hs _).mp hi |>.trans_lt (by linarith only [hv]))
  have h1 : dim P ≤ s.card := by
    rw [← hd,← null_dim,← cut_dim u]
    refine (incident (null_orthogonal D) ?_).1
    intro x hx hx0
    by_contra hn
    have hh := h.above (norm_nonneg V) hn (by
      intro i hi
      apply lt_of_not_ge
      intro hz
      have hh := congrArg (fun z => u.repr z i) hx0
      simp [cut_repr,(hs i).mpr hz,hi] at hh)
    rw [add_apply,(null_eq D x).mp hx,zero_add] at hh
    exact hh.not_ge (V.le_opNorm _)
  have h2 : t.card ≤ dim P := by
    rw [← hd,← null_dim,← cut_dim u]
    refine (incident (cut_orthogonal u t) ?_).1
    intro x hx hx0
    by_contra hn
    have hh := h.below (show 0 ≤ g-‖V‖ by linarith only [hv,norm_nonneg V]) hn (by
      intro i hi
      apply (ht _).mp
      by_contra hz
      have hh := congrArg (fun z => u.repr z i) hx
      simp [cut_repr,hz] at hh
      exact hi hh.symm)
    have hl := hg x ((null_zero _ _).mp hx0)
    have hu : ‖D x‖ ≤ ‖(D+V) x‖ + ‖V x‖ := by
      have hh := norm_sub_le ((D+V) x) (V x)
      rwa [add_apply,add_sub_cancel_right] at hh
    linarith only [hh,hl,hu,V.le_opNorm x]
  have he := Finset.eq_of_subset_of_card_le hst (h2.trans h1)
  exact ⟨s,h1.antisymm (he ▸ h2) |>.symm,fun i hi => (hs _).mp hi,
    fun i hi => le_of_not_gt fun hh => hi (he ▸ (ht _).mpr hh)⟩

theorem leak_stable (h : Graded P D V G) (ht : Takagi P (D+V) u w m J)
    (s : Finset ι) (hv : ‖V‖ < g) (hs : ∀ i ∉ s, g-‖V‖ ≤ m i) :
    leak P (cut u s) ≤ leak P (nullSpace D) / (1-‖V‖/g) := by
  have hg := (norm_nonneg _).trans_lt hv
  have hd : 0 < 1-‖V‖/g := sub_pos.mpr ((div_lt_one hg).mpr hv)
  have hn : 0 ≤ leak P (nullSpace D) := norm_nonneg _
  apply opNorm_le_bound _ (by positivity)
  intro x
  let p := P x
  let r := nullSpace D p
  let L := cut u s
  have hl := cut_orthogonal u s
  have hi : L ((1-L) r) = 0 := by simp [L,hl.idem]
  have hu : (g-‖V‖)*‖(1-L) r‖ ≤ ‖V‖*‖p-r‖ := by
    have hr : D r = 0 := (null_eq D r).mp ((null_orthogonal D).idem p)
    have hp : V p = 0 := by change (V*P) x = 0; rw [h.right]; rfl
    have he : (D+V) ((1-L) r) = (1-cut w s) ((D+V) r) := by
      change (D+V) (r-cut u s r) = (D+V) r - (cut w s * (D+V)) r
      rw [map_sub,cut_intertwine ht.col]; rfl
    have hb : (D+V) r = V (r-p) := by rw [add_apply,hr,zero_add,map_sub,hp,sub_zero]
    refine (ht.floor (sub_nonneg.mpr hv.le) s hi hs).trans ?_
    rw [he]
    refine ((cut_orthogonal w s).perp.short _).trans ?_
    rw [hb,norm_sub_rev p r]
    exact V.le_opNorm _
  have hb : ‖(1-L) p‖ ≤ ‖p-r‖ + ‖(1-L) r‖ := by
    conv_lhs => rw [← sub_add_cancel p r,map_add]
    exact (norm_add_le _ _).trans (add_le_add_left (hl.perp.short _) _)
  have he : ‖p-r‖ ≤ leak P (nullSpace D)*‖x‖ := ((1-nullSpace D)*P).le_opNorm x
  change ‖(1-L) p‖ ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  refine le_trans ?_ he
  apply le_of_mul_le_mul_left _ hg
  have hdiv : g * (‖(1-L) p‖ * (1-‖V‖/g)) = (g-‖V‖)*‖(1-L) p‖ := by
    field_simp
  rw [hdiv]
  have hh := sub_nonneg.mpr hv.le
  linear_combination (g-‖V‖)*hb + hu

/-- Selection and stability are joint conclusions for a single set of columns. -/
theorem light_stability (h : Graded P D V G) (ht : Takagi P (D+V) u w m J)
    (hd : Module.finrank ℂ D.toLinearMap.ker = dim P)
    (hg : ∀ x ∈ D.toLinearMap.kerᗮ, g*‖x‖ ≤ ‖D x‖) (hv : ‖V‖ < g/2) :
    ∃ s : Finset ι, s.card = dim P ∧
      (∀ i ∈ s, m i ≤ ‖V‖) ∧ (∀ i ∉ s, g-‖V‖ ≤ m i) ∧
      mixing P u s ≤ leak P (nullSpace D)^2 / (1-‖V‖/g)^2 := by
  obtain ⟨s,hc,hl,hr⟩ := light_group ht hd hg hv
  refine ⟨s,hc,hl,hr,?_⟩
  have hv' : ‖V‖ < g := by linarith only [hv,norm_nonneg V]
  rw [mixing,← heavy_block h.active,← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (leak_stable h ht s hv' hr) 2

end GHUX.Envelope
