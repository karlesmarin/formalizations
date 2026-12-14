/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Quantitative perturbation of simple roots

Mathlib does not provide a quantitative form of the continuity of roots. Here:

1. `exists_root_perturb`: scalar, on functions. If `g` is differentiable on the interval
   `[x₀-ρ, x₀+ρ]`, `g x₀ = 0`, `κ ≤ |g'|` there, and `h` is continuous with `|h| ≤ η < κρ`, then
   `g + h` has a root at distance `≤ η/κ` from `x₀` (unique if `g + h` is strictly monotone).
   `g'` need not be continuous: Mathlib's Darboux theorem is used.
2. `exists_poly_root_perturb`: the case of polynomials, with the bound `eval_abs_le_sum_coeff`
   of `E.eval` by the coefficients.
3. `exists_roots_perturb`: several roots in disjoint intervals; the perturbed polynomial has
   exactly one root in each interval and no other.
4. `exists_roots_perturb_sorted`: with ordered intervals, the ordered list of roots is `y`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open Set Finset Polynomial

namespace GHUX.General

/-! ### 1. Escalar -/

/-- Case `g' ≥ κ`: `g + h` has a root in `[x₀-η/κ, x₀+η/κ]`. -/
theorem exists_root_perturb_pos {g g' h : ℝ → ℝ} {x₀ κ ρ η : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hg : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), HasDerivAt g (g' x) x) (hg0 : g x₀ = 0)
    (hpos : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), κ ≤ g' x)
    (hh : ContinuousOn h (Icc (x₀ - ρ) (x₀ + ρ)))
    (hη : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |h x| ≤ η) (hηκ : η < κ * ρ) :
    ∃ x₁ ∈ Icc (x₀ - ρ) (x₀ + ρ), g x₁ + h x₁ = 0 ∧ |x₁ - x₀| ≤ η / κ := by
  have hx₀ : x₀ ∈ Icc (x₀ - ρ) (x₀ + ρ) := ⟨by linarith, by linarith⟩
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) (hη x₀ hx₀)
  have hδρ : η / κ < ρ := by rw [div_lt_iff₀ hκ]; linarith
  have hδ0 : 0 ≤ η / κ := div_nonneg hη0 hκ.le
  have hκδ : κ * (η / κ) = η := by field_simp
  have hcont : ContinuousOn g (Icc (x₀ - ρ) (x₀ + ρ)) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (fun x => g x - κ * x) (Icc (x₀ - ρ) (x₀ + ρ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g' x - κ * 1)
      (convex_Icc _ _) ((hcont.sub (continuousOn_const.mul continuousOn_id))) ?_ ?_
    · intro x hx
      exact (((hg x (interior_subset hx)).sub ((hasDerivAt_id x).const_mul κ))).hasDerivWithinAt
    · intro x hx
      have := hpos x (interior_subset hx)
      linarith
  have ha : x₀ - η / κ ∈ Icc (x₀ - ρ) (x₀ + ρ) := ⟨by linarith, by linarith⟩
  have hb : x₀ + η / κ ∈ Icc (x₀ - ρ) (x₀ + ρ) := ⟨by linarith, by linarith⟩
  have h1 := hmono ha hx₀ (by linarith)
  have h2 := hmono hx₀ hb (by linarith)
  simp only at h1 h2
  have hga : g (x₀ - η / κ) ≤ -η := by nlinarith
  have hgb : η ≤ g (x₀ + η / κ) := by nlinarith
  have hsub : Icc (x₀ - η / κ) (x₀ + η / κ) ⊆ Icc (x₀ - ρ) (x₀ + ρ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hφ : ContinuousOn (fun x => g x + h x) (Icc (x₀ - η / κ) (x₀ + η / κ)) :=
    (hcont.add hh).mono hsub
  have hle : x₀ - η / κ ≤ x₀ + η / κ := by linarith
  have hpa := (abs_le.1 (hη _ ha)).1
  have hpb := (abs_le.1 (hη _ hb)).2
  have hpb' := (abs_le.1 (hη _ hb)).1
  have hpa' := (abs_le.1 (hη _ ha)).2
  have hmem : (0 : ℝ) ∈ Icc (g (x₀ - η / κ) + h (x₀ - η / κ)) (g (x₀ + η / κ) + h (x₀ + η / κ)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x₁, hx₁, hx₁0⟩ := intermediate_value_Icc hle hφ hmem
  refine ⟨x₁, hsub hx₁, hx₁0, ?_⟩
  rw [abs_le]
  constructor <;> linarith [hx₁.1, hx₁.2]

/-- **Scalar perturbation of a simple root.** `g` differentiable on `I = [x₀-ρ, x₀+ρ]` with
`g x₀ = 0` and `κ ≤ |g'|` on `I`; `h` continuous with `|h| ≤ η < κρ` on `I`. Then `g + h` has a
root `x₁ ∈ I` with `|x₁ - x₀| ≤ η/κ`. Continuity of `g'` is not required (Darboux). -/
theorem exists_root_perturb {g g' h : ℝ → ℝ} {x₀ κ ρ η : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hg : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), HasDerivAt g (g' x) x) (hg0 : g x₀ = 0)
    (hκg : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), κ ≤ |g' x|)
    (hh : ContinuousOn h (Icc (x₀ - ρ) (x₀ + ρ)))
    (hη : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |h x| ≤ η) (hηκ : η < κ * ρ) :
    ∃ x₁ ∈ Icc (x₀ - ρ) (x₀ + ρ), (g + h) x₁ = 0 ∧ |x₁ - x₀| ≤ η / κ := by
  have hne : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), g' x ≠ 0 := by
    intro x hx h0
    have := hκg x hx
    rw [h0, abs_zero] at this
    linarith
  have hconv : Convex ℝ (Icc (x₀ - ρ) (x₀ + ρ)) := convex_Icc _ _
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hconv
      (fun x hx => (hg x hx).hasDerivWithinAt) hne with hneg | hpos
  · obtain ⟨x₁, hx₁, h0, hd⟩ := exists_root_perturb_pos (g := fun x => -g x)
      (g' := fun x => -g' x) (h := fun x => -h x) hκ hρ (fun x hx => (hg x hx).neg)
      (by simp [hg0]) (fun x hx => by
        have := hκg x hx
        rw [abs_of_neg (hneg x hx)] at this
        exact this) hh.neg (fun x hx => by simpa using hη x hx) hηκ
    exact ⟨x₁, hx₁, by simp only [Pi.add_apply]; linarith, hd⟩
  · obtain ⟨x₁, hx₁, h0, hd⟩ := exists_root_perturb_pos hκ hρ hg hg0
      (fun x hx => by
        have := hκg x hx
        rwa [abs_of_pos (hpos x hx)] at this) hh hη hηκ
    exact ⟨x₁, hx₁, h0, hd⟩

/-- Uniqueness: if `g + h` is strictly monotone on `I`, it has at most one root in `I`. -/
theorem root_unique_of_strictMonoOn {φ : ℝ → ℝ} {I : Set ℝ} (hφ : StrictMonoOn φ I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hfa : φ a = 0) (hfb : φ b = 0) : a = b :=
  hφ.injOn ha hb (hfa.trans hfb.symm)

/-- Existing perturbed root and, if `g + h` is strictly monotone on `I`, unique in `I`. -/
theorem existsUnique_root_perturb {g g' h : ℝ → ℝ} {x₀ κ ρ η : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hg : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), HasDerivAt g (g' x) x) (hg0 : g x₀ = 0)
    (hκg : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), κ ≤ |g' x|)
    (hh : ContinuousOn h (Icc (x₀ - ρ) (x₀ + ρ)))
    (hη : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |h x| ≤ η) (hηκ : η < κ * ρ)
    (hmono : StrictMonoOn (g + h) (Icc (x₀ - ρ) (x₀ + ρ))) :
    ∃! x₁, x₁ ∈ Icc (x₀ - ρ) (x₀ + ρ) ∧ (g + h) x₁ = 0 ∧ |x₁ - x₀| ≤ η / κ := by
  obtain ⟨x₁, hx, h0, hd⟩ := exists_root_perturb hκ hρ hg hg0 hκg hh hη hηκ
  exact ⟨x₁, ⟨hx, h0, hd⟩, fun y hy =>
    root_unique_of_strictMonoOn hmono hy.1 hx hy.2.1 h0⟩

/-! ### 2. Polinomios -/

/-- Bound of a polynomial by its coefficients: `|E.eval x| ≤ Σ_{i ≤ n} |E.coeff i| · R^i`
for `|x| ≤ R` and `natDegree E ≤ n`. -/
theorem eval_abs_le_sum_coeff (E : ℝ[X]) {n : ℕ} (hn : E.natDegree ≤ n) {R x : ℝ}
    (hx : |x| ≤ R) :
    |E.eval x| ≤ ∑ i ∈ range (n + 1), |E.coeff i| * R ^ i := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx i) (abs_nonneg _)

/-- If all the coefficients (up to `n`) are `≤ ε` in absolute value, `|E.eval x| ≤ ε · Σ R^i`. -/
theorem eval_abs_le_of_coeff_le (E : ℝ[X]) {n : ℕ} (hn : E.natDegree ≤ n) {R x ε : ℝ}
    (hx : |x| ≤ R) (hε : ∀ i ≤ n, |E.coeff i| ≤ ε) :
    |E.eval x| ≤ ε * ∑ i ∈ range (n + 1), R ^ i := by
  refine (eval_abs_le_sum_coeff E hn hx).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hR : 0 ≤ R := le_trans (abs_nonneg _) hx
  exact mul_le_mul_of_nonneg_right (hε i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (pow_nonneg hR i)

/-- **Perturbation of a simple root of a polynomial.** `P.eval x₀ = 0`, `κ ≤ |P'|` on
`I = [x₀-ρ, x₀+ρ]`, `|E.eval| ≤ η < κρ` on `I`. Then `P + E` has a root in `I`
with `|x₁ - x₀| ≤ η/κ`. -/
theorem exists_poly_root_perturb (P E : ℝ[X]) {x₀ κ ρ η : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hP : P.eval x₀ = 0)
    (hκP : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), κ ≤ |P.derivative.eval x|)
    (hE : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |E.eval x| ≤ η) (hηκ : η < κ * ρ) :
    ∃ x₁ ∈ Icc (x₀ - ρ) (x₀ + ρ), (P + E).eval x₁ = 0 ∧ |x₁ - x₀| ≤ η / κ := by
  obtain ⟨x₁, hx, h0, hd⟩ := exists_root_perturb (g := fun x => P.eval x)
    (g' := fun x => P.derivative.eval x) (h := fun x => E.eval x) hκ hρ
    (fun x _ => P.hasDerivAt x) hP hκP E.continuous.continuousOn hE hηκ
  exact ⟨x₁, hx, by simpa using h0, hd⟩

/-- **Perturbation by coefficients.** With `natDegree E ≤ n`, `|E.coeff i| ≤ ε` (`i ≤ n`),
`|x| ≤ R` on `I` and `ε · Σ_{i≤n} R^i < κρ`, `P + E` has a root `x₁ ∈ I` with
`|x₁ - x₀| ≤ ε · (Σ_{i≤n} R^i) / κ`. -/
theorem exists_poly_root_perturb_coeff (P E : ℝ[X]) {n : ℕ} (hn : E.natDegree ≤ n)
    {x₀ κ ρ R ε : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hP : P.eval x₀ = 0)
    (hκP : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), κ ≤ |P.derivative.eval x|)
    (hR : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |x| ≤ R) (hε : ∀ i ≤ n, |E.coeff i| ≤ ε)
    (hsmall : ε * ∑ i ∈ range (n + 1), R ^ i < κ * ρ) :
    ∃ x₁ ∈ Icc (x₀ - ρ) (x₀ + ρ), (P + E).eval x₁ = 0 ∧
      |x₁ - x₀| ≤ ε * (∑ i ∈ range (n + 1), R ^ i) / κ :=
  exists_poly_root_perturb P E hκ hρ hP hκP
    (fun x hx => eval_abs_le_of_coeff_le E hn (hR x hx) hε) hsmall

/-! ### 3. Several roots in disjoint intervals -/

/-- **Several simple roots.** `P` of degree `≤ n` with roots `x j` (`j : Fin n`), intervals
`Icc (x j - ρ j) (x j + ρ j)` pairwise disjoint, `κ j ≤ |P'|` on interval `j`, `|t| ≤ R`
on all of them. `Q ≠ 0` of degree `≤ n` with `|Q.coeff i - P.coeff i| ≤ ε` for `i ≤ n`, and
`ε · Σ_{i≤n} R^i < κ j ρ j` for all `j`. Then `Q` has exactly one root `y j` in each
interval, `|y j - x j| ≤ ε · (Σ R^i) / κ j`, has no other roots, and `Q.roots = {y j}`. -/
theorem exists_roots_perturb (n : ℕ) (P Q : ℝ[X]) (x ρ κ : Fin n → ℝ) {R ε : ℝ}
    (hκ : ∀ j, 0 < κ j) (hρ : ∀ j, 0 < ρ j) (hP : ∀ j, P.eval (x j) = 0)
    (hκP : ∀ j, ∀ t ∈ Icc (x j - ρ j) (x j + ρ j), κ j ≤ |P.derivative.eval t|)
    (hdisj : Pairwise fun i j => Disjoint (Icc (x i - ρ i) (x i + ρ i)) (Icc (x j - ρ j) (x j + ρ j)))
    (hR : ∀ j, ∀ t ∈ Icc (x j - ρ j) (x j + ρ j), |t| ≤ R)
    (hPn : P.natDegree ≤ n) (hQ0 : Q ≠ 0) (hQn : Q.natDegree ≤ n)
    (hε : ∀ i ≤ n, |Q.coeff i - P.coeff i| ≤ ε)
    (hsmall : ∀ j, ε * ∑ i ∈ range (n + 1), R ^ i < κ j * ρ j) :
    ∃ y : Fin n → ℝ,
      (∀ j, y j ∈ Icc (x j - ρ j) (x j + ρ j) ∧ Q.IsRoot (y j) ∧
        |y j - x j| ≤ ε * (∑ i ∈ range (n + 1), R ^ i) / κ j) ∧
      (∀ j, ∀ t ∈ Icc (x j - ρ j) (x j + ρ j), Q.IsRoot t → t = y j) ∧
      Q.roots = (Finset.univ : Finset (Fin n)).val.map y := by
  have hEn : (Q - P).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hQn hPn)
  have hex : ∀ j, ∃ z ∈ Icc (x j - ρ j) (x j + ρ j), Q.IsRoot z ∧
      |z - x j| ≤ ε * (∑ i ∈ range (n + 1), R ^ i) / κ j := by
    intro j
    obtain ⟨z, hz, h0, hd⟩ := exists_poly_root_perturb_coeff P (Q - P) hEn (hκ j) (hρ j) (hP j)
      (hκP j) (hR j) (fun i hi => by simpa [coeff_sub] using hε i hi) (hsmall j)
    exact ⟨z, hz, by simpa using h0, hd⟩
  choose y hyI hyR hyd using hex
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (hyI i) (hij ▸ hyI j)
  have hsub : (Finset.univ.map ⟨y, hinj⟩ : Finset ℝ) ⊆ Q.roots.toFinset := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hz
    rw [Multiset.mem_toFinset, mem_roots hQ0]
    exact hyR j
  have hcardn : (Finset.univ.map ⟨y, hinj⟩ : Finset ℝ).card = n := by simp
  have hcard : Q.roots.toFinset.card ≤ n :=
    (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hQn)
  have heq : (Finset.univ.map ⟨y, hinj⟩ : Finset ℝ) = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardn]; exact hcard)
  refine ⟨y, fun j => ⟨hyI j, hyR j, hyd j⟩, ?_, ?_⟩
  · intro j t ht hroot
    have : t ∈ (Finset.univ.map ⟨y, hinj⟩ : Finset ℝ) := by
      rw [heq, Multiset.mem_toFinset, mem_roots hQ0]; exact hroot
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 this
    by_cases hkj : k = j
    · subst hkj; rfl
    · exact absurd ht (Set.disjoint_left.1 (hdisj hkj) (hyI k))
  · have hnd : ((Finset.univ : Finset (Fin n)).val.map y).Nodup :=
      (Finset.univ.nodup).map hinj
    have hle : (Finset.univ : Finset (Fin n)).val.map y ≤ Q.roots := by
      rw [Multiset.le_iff_subset hnd]
      intro z hz
      have : z ∈ (Finset.univ.map ⟨y, hinj⟩ : Finset ℝ) := by simpa using hz
      rw [heq] at this
      exact Multiset.mem_toFinset.1 this
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    simpa using (card_roots' Q).trans hQn

/-! ### 4. Ordered intervals: the ordered list of roots -/

/-- **Ordered roots.** Like `exists_roots_perturb`, but with ordered intervals
(`x i + ρ i < x j - ρ j` for `i < j`; this implies disjoint). Then `y` is strictly
increasing and the ordered list of roots of `Q` is exactly `List.ofFn y`: the `j`-th root
of `Q` in increasing order is the one in interval `j`. -/
theorem exists_roots_perturb_sorted (n : ℕ) (P Q : ℝ[X]) (x ρ κ : Fin n → ℝ) {R ε : ℝ}
    (hκ : ∀ j, 0 < κ j) (hρ : ∀ j, 0 < ρ j) (hP : ∀ j, P.eval (x j) = 0)
    (hκP : ∀ j, ∀ t ∈ Icc (x j - ρ j) (x j + ρ j), κ j ≤ |P.derivative.eval t|)
    (hord : ∀ i j : Fin n, i < j → x i + ρ i < x j - ρ j)
    (hR : ∀ j, ∀ t ∈ Icc (x j - ρ j) (x j + ρ j), |t| ≤ R)
    (hPn : P.natDegree ≤ n) (hQ0 : Q ≠ 0) (hQn : Q.natDegree ≤ n)
    (hε : ∀ i ≤ n, |Q.coeff i - P.coeff i| ≤ ε)
    (hsmall : ∀ j, ε * ∑ i ∈ range (n + 1), R ^ i < κ j * ρ j) :
    ∃ y : Fin n → ℝ, StrictMono y ∧
      (∀ j, y j ∈ Icc (x j - ρ j) (x j + ρ j) ∧ Q.IsRoot (y j) ∧
        |y j - x j| ≤ ε * (∑ i ∈ range (n + 1), R ^ i) / κ j) ∧
      Q.roots.sort (· ≤ ·) = List.ofFn y := by
  have hdisj : Pairwise fun i j => Disjoint (Icc (x i - ρ i) (x i + ρ i)) (Icc (x j - ρ j) (x j + ρ j)) := by
    have key : ∀ i j : Fin n, i < j →
        Disjoint (Icc (x i - ρ i) (x i + ρ i)) (Icc (x j - ρ j) (x j + ρ j)) := by
      intro i j hij
      refine Set.disjoint_left.2 fun t hti htj => ?_
      have := hord i j hij
      linarith [hti.2, htj.1]
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h
    · exact (key j i h).symm
  obtain ⟨y, hy, -, hroots⟩ := exists_roots_perturb n P Q x ρ κ hκ hρ hP hκP hdisj hR hPn hQ0 hQn hε hsmall
  have hmono : StrictMono y := fun i j hij => by
    have := hord i j hij
    linarith [(hy i).1.2, (hy j).1.1]
  refine ⟨y, hmono, hy, ?_⟩
  have hperm : (Q.roots.sort (· ≤ ·) : Multiset ℝ) = ((List.ofFn y : List ℝ) : Multiset ℝ) := by
    rw [Multiset.sort_eq, hroots, Fin.univ_val_map]
  exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
    (List.pairwise_ofFn.2 fun i j hij => (hmono hij).le) (Multiset.coe_eq_coe.1 hperm)

end GHUX.General
