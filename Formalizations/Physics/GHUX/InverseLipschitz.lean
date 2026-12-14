/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Lipschitz inverse of a full-rank injection on a compact set

If `f` is strictly differentiable at each point of a compact set `K`, with injective derivative,
and is injective on `K`, there exists `C` with `‖x - y‖ ≤ C * ‖f x - f y‖` on `K`. It is the
compactness step of the proofs of the theorems `th:peso` and `th:siete` of GHU X
(appendix `app:peso`: «A full-rank injection on a compact box admits a Lipschitz inverse»).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Metric Set Function
open scoped NNReal Topology

namespace GHUX.General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local bound: an injective strict derivative gives a Lipschitz inverse near the point. -/
theorem local_bound {f : E → F} {f' : E →L[ℝ] F} {a : E} (hd : HasStrictFDerivAt f f' a)
    (hi : Injective f') :
    ∃ s ∈ 𝓝 a, ∃ C : ℝ, ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ C * ‖f x - f y‖ := by
  obtain ⟨k, hk0, hk⟩ := (f' : E →ₗ[ℝ] F).injective_iff_antilipschitz.mp hi
  have hc : (0 : ℝ≥0) < (2 * k)⁻¹ := by positivity
  obtain ⟨s, hs, ha⟩ := hd.approximates_deriv_on_nhds (c := (2 * k)⁻¹) (Or.inr hc)
  refine ⟨s, hs, 2 * k, fun x hx y hy => ?_⟩
  have h1 : ‖f x - f y - f' (x - y)‖ ≤ ((2 * k)⁻¹ : ℝ≥0) * ‖x - y‖ := ha x hx y hy
  have h2 : ‖x - y‖ ≤ k * ‖f' (x - y)‖ := by
    have := hk.le_mul_dist (x - y) 0
    simpa [dist_zero_right] using this
  have h3 : ‖f' (x - y)‖ ≤ ‖f x - f y‖ + ‖f x - f y - f' (x - y)‖ := by
    have := norm_sub_le (f x - f y) (f x - f y - f' (x - y))
    simpa using this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hcoe : (((2 * k)⁻¹ : ℝ≥0) : ℝ) = (2 * (k : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe] at h1
  have h4 : (k : ℝ) * ((2 * (k : ℝ))⁻¹ * ‖x - y‖) = ‖x - y‖ / 2 := by
    field_simp
  have h5 : ‖x - y‖ ≤ k * ‖f x - f y‖ + ‖x - y‖ / 2 := by
    calc ‖x - y‖ ≤ k * ‖f' (x - y)‖ := h2
      _ ≤ k * (‖f x - f y‖ + (2 * (k : ℝ))⁻¹ * ‖x - y‖) := by gcongr; linarith
      _ = k * ‖f x - f y‖ + ‖x - y‖ / 2 := by rw [mul_add, h4]
  linarith

/-- **Lipschitz inverse by compactness.** A strictly differentiable map with injective derivative
at each point of a compact set `K`, and injective on `K`, has a Lipschitz inverse on `K`. -/
theorem exists_inverse_lipschitz {K : Set E} (hK : IsCompact K) {f : E → F} {f' : E → E →L[ℝ] F}
    (hd : ∀ x ∈ K, HasStrictFDerivAt f (f' x) x) (hi : ∀ x ∈ K, Injective (f' x))
    (hinj : InjOn f K) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ C * ‖f x - f y‖ := by
  classical
  -- Local radii and constants.
  have hloc : ∀ x ∈ K, ∃ r > (0 : ℝ), ∃ C : ℝ,
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖y - z‖ ≤ C * ‖f y - f z‖ := by
    intro x hx
    obtain ⟨s, hs, C, hC⟩ := local_bound (hd x hx) (hi x hx)
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, C, fun y hy z hz => hC y (hrs hy) z (hrs hz)⟩
  choose! r hr C hC using hloc
  -- Subrecubrimiento finito.
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : t => ball ((i : K) : E) (r i)) (fun _ => isOpen_ball)
    (fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
  set Cs : ℝ := ∑ i ∈ t, |C i| with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  -- Nearby pairs.
  have hnear : ∀ y ∈ K, ∀ z ∈ K, dist z y < δ → ‖y - z‖ ≤ Cs * ‖f y - f z‖ := by
    intro y hy z hz hyz
    obtain ⟨⟨i, hit⟩, hsub⟩ := hleb y hy
    have hyb : y ∈ ball ((i : K) : E) (r i) := hsub (mem_ball_self hδ)
    have hzb : z ∈ ball ((i : K) : E) (r i) := hsub (mem_ball.mpr hyz)
    have hb := hC i i.2 y hyb z hzb
    have hle : C i ≤ Cs := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun j : K => |C (j : E)|) (fun _ _ => abs_nonneg _) hit)
    exact hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  -- Distant pairs: positive minimum of ‖f y - f z‖ on a compact set.
  set S : Set (E × E) := (K ×ˢ K) ∩ {p | δ ≤ dist p.1 p.2} with hSdef
  have hScomp : IsCompact S :=
    (hK.prod hK).inter_right (isClosed_le continuous_const continuous_dist)
  have hfc : ContinuousOn f K := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun p : E × E => ‖f p.1 - f p.2‖) S := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub
    · exact hfc.comp continuous_fst.continuousOn (fun p hp => hp.1.1)
    · exact hfc.comp continuous_snd.continuousOn (fun p hp => hp.1.2)
  by_cases hS : S.Nonempty
  · obtain ⟨p0, hp0, hmin⟩ := hScomp.exists_isMinOn hS hg
    set m := ‖f p0.1 - f p0.2‖ with hmdef
    have hm : 0 < m := by
      rw [hmdef, norm_pos_iff, sub_ne_zero]
      intro h
      have := hinj hp0.1.1 hp0.1.2 h
      have h2 : δ ≤ dist p0.1 p0.2 := hp0.2
      rw [this, dist_self] at h2
      linarith
    set D := Metric.diam K
    have hD : 0 ≤ D := Metric.diam_nonneg
    refine ⟨Cs + D / m, fun y hy z hz => ?_⟩
    by_cases hyz : dist z y < δ
    · have := hnear y hy z hz hyz
      have : 0 ≤ D / m * ‖f y - f z‖ := by positivity
      nlinarith [hnear y hy z hz hyz]
    · rw [not_lt] at hyz
      have hpS : (y, z) ∈ S := ⟨⟨hy, hz⟩, by simpa [dist_comm] using hyz⟩
      have hmy : m ≤ ‖f y - f z‖ := hmin hpS
      have hdist : ‖y - z‖ ≤ D := by
        rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hK.isBounded hy hz
      have h1 : D = D / m * m := by field_simp
      have h2 : D / m * m ≤ D / m * ‖f y - f z‖ :=
        mul_le_mul_of_nonneg_left hmy (by positivity)
      have h3 : 0 ≤ Cs * ‖f y - f z‖ := by positivity
      nlinarith
  · refine ⟨Cs, fun y hy z hz => ?_⟩
    by_cases hyz : dist z y < δ
    · exact hnear y hy z hz hyz
    · rw [not_lt] at hyz
      exact absurd ⟨(y, z), ⟨⟨hy, hz⟩, by simpa [dist_comm] using hyz⟩⟩ hS

end GHUX.General
