/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.CondicionDeriv
public import Formalizations.Physics.GHUX.CondicionRoots

/-!
# The masses depend in a Lipschitz way on the coefficients (GHU X, T7)

`levels_perturb`: uniformly on the box, if the thirteen coefficients `data k` of two parameters of
the box differ by less than `ε ≤ ε₁`, the signed roots `f · levels j` differ by less than `K ε`.
It is obtained from `GHUX.General.exists_roots_perturb_sorted` (ordered simple roots, uniform
separation `signed_gap`) and from `deriv_lower`. Hence `masses_perturb`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Polynomial Finset

namespace GHUX.Condicion
open GHUX.Spectral GHUX.Spectral.Parameters GHUX.RingMatrix
noncomputable section

theorem levels_perturb :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ K : ℝ, 0 < K ∧ ∀ p q : Parameters, Box p → Box q → ∀ ε : ℝ, 0 ≤ ε →
      ε ≤ ε₁ → (∀ k ≤ 13, |q.data k - p.data k| ≤ ε) →
        ∀ j : Fin 13, |q.f * q.levels j - p.f * p.levels j| ≤ K * ε := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 / 5) ^ 12 / 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = κ / (12 * 50001 ^ 11) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ range 14, (25001 : ℝ) ^ i := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ5 : ρ < 1 / 5 := by rw [hρ, hκ]; norm_num
  have hS0 : 0 < S := by rw [hS]; positivity
  refine ⟨κ * ρ / (2 * S), by positivity, S / κ, by positivity, ?_⟩
  intro p q hp hq ε hε0 hε1 hd j
  have hfp := hp.fpos
  have hfq := hq.fpos
  have hfp' : p.f ≥ 500 := hp.f.1
  have hfp'' : p.f ≤ 5000 := hp.f.2
  set r : Fin 13 → ℝ := fun i => p.f * p.levels i with hr
  have hrsep : ∀ a b : Fin 13, a < b → 2 / 5 ≤ r a - r b := by
    intro a b hab
    have := levels_sep hp hab
    simp only [hr]
    nlinarith
  have hrB : ∀ i, |r i| ≤ 25000 := by
    intro i
    have h1 := GHUX.Spectral.Gap.signed_bounds hp i
    simp only [hr]
    rw [abs_mul, abs_of_pos hfp]
    nlinarith [abs_nonneg (p.levels i)]
  -- data for the perturbation lemma
  set x : Fin 13 → ℝ := fun j => r (Fin.rev j) with hx
  have hPeq := physPoly_eq_prod hp
  have hord : ∀ i j : Fin 13, i < j → x i + ρ < x j - ρ := by
    intro i j hij
    have := hrsep (Fin.rev j) (Fin.rev i) (by simpa using hij)
    simp only [hx]
    linarith
  have hκP : ∀ j, ∀ t ∈ Set.Icc (x j - ρ) (x j + ρ), κ ≤ |(physPoly p).derivative.eval t| := by
    intro j t ht
    rw [hPeq]
    have := deriv_lower r (g := 2 / 5) (B := 25000) (ρ := ρ) (by norm_num)
      (fun a b hab => by
        rcases lt_or_gt_of_ne hab with h | h
        · have := hrsep a b h
          rw [abs_of_nonneg (by linarith)]; linarith
        · have := hrsep b a h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
      hrB hρ0.le (by linarith) (by linarith)
      (by rw [hρ, hκ]; norm_num [div_mul_eq_mul_div]) (Fin.rev j)
      (t := t) (by rw [abs_le]; constructor <;> [linarith [ht.1, show x j = r (Fin.rev j) from rfl]; linarith [ht.2, show x j = r (Fin.rev j) from rfl]])
    convert this using 2
    rw [hκ]; norm_num
  have hR : ∀ j, ∀ t ∈ Set.Icc (x j - ρ) (x j + ρ), |t| ≤ 25001 := by
    intro j t ht
    have := hrB (Fin.rev j)
    have hxj : x j = r (Fin.rev j) := rfl
    rw [abs_le] at this ⊢
    constructor <;> linarith [ht.1, ht.2]
  have hε' : ∀ i ≤ 13, |(physPoly q).coeff i - (physPoly p).coeff i| ≤ ε := by
    intro i hi
    rw [physPoly_coeff q hi, physPoly_coeff p hi]
    exact hd (13 - i) (by omega)
  have hsmall : ∀ _ : Fin 13, ε * ∑ i ∈ range (13 + 1), (25001 : ℝ) ^ i < κ * ρ := by
    intro _
    have : ε * S ≤ κ * ρ / 2 := by
      calc ε * S ≤ (κ * ρ / (2 * S)) * S := mul_le_mul_of_nonneg_right hε1 hS0.le
        _ = κ * ρ / 2 := by field_simp
    have h2 : 0 < κ * ρ := by positivity
    rw [hS] at this; exact lt_of_le_of_lt this (by linarith)
  obtain ⟨y, hy, hyr, -⟩ := GHUX.General.exists_roots_perturb_sorted 13 (physPoly p) (physPoly q) x
    (fun _ => ρ) (fun _ => κ) (R := 25001) (ε := ε) (fun _ => hκ0) (fun _ => hρ0)
    (fun j => physPoly_eval_root p (Fin.rev j))
    (fun j t ht => hκP j t ht) hord hR
    (physPoly_natDegree_le p) (physPoly_monic q).ne_zero (physPoly_natDegree_le q) hε' hsmall
  -- identify y with the signed roots of q
  set z : Fin 13 → ℝ := fun j => y (Fin.rev j) / q.f with hz
  have hzanti : StrictAnti z := by
    intro a b hab
    simp only [hz]
    exact div_lt_div_of_pos_right (hy (Fin.rev_lt_rev.mpr hab)) hfq
  have hzr : ∀ j, (uPoly q).eval (z j) = 0 := by
    intro j
    have h0 := (hyr (Fin.rev j)).2.1
    have h1 : (physPoly q).eval (q.f * z j) = 0 := by
      have : q.f * z j = y (Fin.rev j) := by simp only [hz]; field_simp
      rw [this]; exact h0
    rw [physPoly_eval_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hfq.ne')
  have hlev := levels_eq_of_roots q z hzanti hzr
  have hq' : q.f * q.levels j = y (Fin.rev j) := by
    rw [hlev]; simp only [hz]; field_simp
  have hxr : x (Fin.rev j) = p.f * p.levels j := by simp [hx, hr]
  have hb := (hyr (Fin.rev j)).2.2
  rw [hq', ← hxr]
  calc |y (Fin.rev j) - x (Fin.rev j)| ≤ ε * (∑ i ∈ range (13 + 1), (25001 : ℝ) ^ i) / κ := hb
    _ = S / κ * ε := by simp only [hS]; ring

end

end GHUX.Condicion
