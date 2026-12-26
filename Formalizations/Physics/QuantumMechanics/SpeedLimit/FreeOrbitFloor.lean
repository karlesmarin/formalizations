/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.QuditEntangling
public import Mathlib.Data.Nat.Choose.Cast

/-!
# A time floor from a free set of states and an involution

A control problem splits into a part that costs nothing (local rotations; a linear drive) and a
bounded part that costs time (a coupling; a Josephson cosine). If the free part maps a set `F` of
unit vectors to itself, each step preserves norms and angles of unit vectors, and each step ends
within angle `J τ` of the free step, a state prepared from `F` stays within angle `J ∑ τ` of `F`. If
moreover a self-adjoint linear involution `S` satisfies `0 ≤ re ⟪g, S g⟫` on `F` and `S t = -t` for
the target, then `‖⟪t, g⟫‖ ≤ 1/√2` on `F`, and preparing `t` from a state of `F` takes
`J ∑ τ ≥ π/4`; with final overlap at least `1 - e` it takes `J ∑ τ ≥ π/4 - arccos (1 - e)`. That
each step stays within `J τ` is a hypothesis here. The space is any complex inner product space, of
any dimension.

## Main results

* `QSL.FreeOrbit.norm_inner_sq_le_half`: odd target against a nonnegative free set
* `QSL.FreeOrbit.exists_free_near`: the state stays within `J ∑ τ` of the free set
* `QSL.FreeOrbit.arccos_sub_le_time`: free-set floor, with tolerance: if every free state has overlap at most `c` with `t` and the final state has overlap at least `1 - e` with `t`, then `arccos c - arccos (1 - e) ≤ J ∑ τ`
* `QSL.FreeOrbit.pi_div_four_sub_le_time`: the common `π/4`
* `QSL.FreeOrbit.mul_exp_neg_sq_le`: the inequality `a e^{-a²/2} ≤ e^{-1/2}` for real `a` (for `a = |α|` the left side is the overlap of a coherent state with the first excited level; that identity is not proved here)
* `QSL.FreeOrbit.swap_product_nonneg`: product states are nonnegative for the swap: `∑ conj (aᵢ bⱼ) aⱼ bᵢ = |∑ conj aᵢ bᵢ|²`
* `QSL.FreeOrbit.stiffness`: the arithmetic identities `k² + 2 C(k,2) = k(2k-1)` and `k² - 2 C(k,2) = k` (the two stiffnesses of the quadratic part of a displaced `b†ᵏ bᵏ`; the expansion is not proved here)

## References

* W. Dür, G. Vidal, J. I. Cirac, N. Linden, S. Popescu, *Entanglement capabilities of nonlocal
  Hamiltonians*, Phys. Rev. Lett. 87 (2001) 137901.
* K. Beauchard, J.-M. Coron, H. Teismann, *Minimal time for the bilinear control of Schrödinger
  equations*, Syst. Control Lett. 71 (2014) 1–6 (a minimal time for Gaussian initial states).
-/

@[expose] public section

noncomputable section

open QSL.Qudit

namespace QSL.FreeOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Odd target against a nonnegative free set.** -/
theorem norm_inner_sq_le_half (S : E →ₗ[ℂ] E)
    (hS : ∀ u v, inner ℂ (S u) v = inner ℂ u (S v)) (hS2 : ∀ u, S (S u) = u)
    {t g : E} (ht : ‖t‖ = 1) (hg : ‖g‖ = 1) (hodd : S t = -t)
    (hpos : 0 ≤ (inner ℂ g (S g)).re) : ‖inner ℂ t g‖ ^ 2 ≤ 1 / 2 := by
  -- the odd part of `g`
  set w := g - S g with hw
  have h1 : inner ℂ t w = 2 * inner ℂ t g := by
    have : inner ℂ t (S g) = -inner ℂ t g := by rw [← hS, hodd, inner_neg_left]
    rw [hw, inner_sub_right, this]; ring
  have hSg : ‖S g‖ ^ 2 = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (S g)
    rw [hS, hS2, inner_self_eq_norm_sq (𝕜 := ℂ), hg] at h
    linarith
  have h2 : ‖w‖ ^ 2 ≤ 2 := by
    have h := norm_sub_sq (𝕜 := ℂ) g (S g)
    rw [hSg, hg] at h
    have hpos' : 0 ≤ RCLike.re (inner ℂ g (S g)) := hpos
    rw [hw, h]; linarith
  have h3 : ‖inner ℂ t w‖ ≤ ‖w‖ := by
    simpa [ht] using norm_inner_le_norm (𝕜 := ℂ) t w
  rw [h1, norm_mul] at h3
  have h4 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h4] at h3
  have h5 : (2 * ‖inner ℂ t g‖) ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  nlinarith

/-- One step of the evolution: duration, true propagator, free propagator. -/
structure Step (E : Type*) where
  /-- duration -/
  τ : ℝ
  /-- true propagator -/
  U : E → E
  /-- free propagator -/
  G : E → E

/-- A step is admissible for the free set `F` and the rate `J`. -/
structure Step.Admissible (F : Set E) (J : ℝ) (s : Step E) : Prop where
  norm_U : ∀ v, ‖v‖ = 1 → ‖s.U v‖ = 1
  angle_U : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → fsAngle (s.U u) (s.U v) = fsAngle u v
  maps : ∀ g ∈ F, s.G g ∈ F
  close : ∀ v, ‖v‖ = 1 → fsAngle (s.U v) (s.G v) ≤ J * s.τ

/-- Final state after a list of steps, the head acting first. -/
def run : List (Step E) → E → E
  | [], v => v
  | s :: l, v => run l (s.U v)

/-- **The state stays within `J ∑ τ` of the free set.** -/
theorem exists_free_near (F : Set E) (hF : ∀ g ∈ F, ‖g‖ = 1) (J : ℝ) (l : List (Step E))
    (hl : ∀ s ∈ l, s.Admissible F J) :
    ∀ v g : E, ‖v‖ = 1 → g ∈ F →
      ‖run l v‖ = 1 ∧ ∃ g' ∈ F, fsAngle (run l v) g' ≤ fsAngle v g + J * (l.map Step.τ).sum := by
  induction l with
  | nil => intro v g hv hg; exact ⟨hv, g, hg, by simp [run]⟩
  | cons s l ih =>
    intro v g hv hg
    have hs := hl s (by simp)
    have hUv := hs.norm_U v hv
    have hUg := hs.norm_U g (hF g hg)
    have hGg := hs.maps g hg
    obtain ⟨h1, g', hg', h2⟩ := ih (fun s' h => hl s' (by simp [h])) (s.U v) (s.G g) hUv hGg
    refine ⟨h1, g', hg', h2.trans ?_⟩
    have h3 := fsAngle_le_fsAngle_add_fsAngle hUv hUg (hF _ hGg)
    rw [hs.angle_U v g hv (hF g hg)] at h3
    have h4 := hs.close g (hF g hg)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- **Free-set floor**, with tolerance: if every free state has overlap at most `c` with `t` and
the final state has overlap at least `1 - e` with `t`, then
`arccos c - arccos (1 - e) ≤ J ∑ τ`. -/
theorem arccos_sub_le_time (F : Set E) (hF : ∀ g ∈ F, ‖g‖ = 1) (J : ℝ) (l : List (Step E))
    (hl : ∀ s ∈ l, s.Admissible F J) {g t : E} (hg : g ∈ F) (ht : ‖t‖ = 1) {c e : ℝ}
    (hc : ∀ g ∈ F, ‖inner ℂ t g‖ ≤ c) (he : 1 - e ≤ ‖inner ℂ t (run l g)‖) :
    Real.arccos c - Real.arccos (1 - e) ≤ J * (l.map Step.τ).sum := by
  obtain ⟨h1, g', hg', h2⟩ := exists_free_near F hF J l hl g g (hF g hg) hg
  rw [fsAngle_self (hF g hg), zero_add] at h2
  have h3 := fsAngle_le_fsAngle_add_fsAngle ht h1 (hF g' hg')
  have h4 : fsAngle t (run l g) ≤ Real.arccos (1 - e) := Real.arccos_le_arccos he
  have h5 : Real.arccos c ≤ fsAngle t g' := Real.arccos_le_arccos (hc g' hg')
  linarith

/-- **The common `π/4`.** An odd target and a free set on which the involution is nonnegative. -/
theorem pi_div_four_sub_le_time (F : Set E) (hF : ∀ g ∈ F, ‖g‖ = 1) (J : ℝ) (l : List (Step E))
    (hl : ∀ s ∈ l, s.Admissible F J) (S : E →ₗ[ℂ] E)
    (hS : ∀ u v, inner ℂ (S u) v = inner ℂ u (S v)) (hS2 : ∀ u, S (S u) = u)
    (hpos : ∀ g ∈ F, 0 ≤ (inner ℂ g (S g)).re) {g t : E} (hg : g ∈ F) (ht : ‖t‖ = 1)
    (hodd : S t = -t) {e : ℝ} (he : 1 - e ≤ ‖inner ℂ t (run l g)‖) :
    Real.pi / 4 - Real.arccos (1 - e) ≤ J * (l.map Step.τ).sum := by
  rw [← arccos_inv_sqrt_two]
  refine arccos_sub_le_time F hF J l hl hg ht (fun g' hg' => ?_) he
  have h := norm_inner_sq_le_half S hS hS2 ht (hF g' hg') hodd (hpos g' hg')
  rw [← Real.sqrt_inv]
  exact Real.le_sqrt_of_sq_le (by simpa using h)

/-- `a e^{-a²/2} ≤ e^{-1/2}`. For `a = |α|` the left side is the overlap of a coherent state with the
first excited level; that identity is not proved here. -/
theorem mul_exp_neg_sq_le (a : ℝ) : a * Real.exp (-a ^ 2 / 2) ≤ Real.exp (-1 / 2) := by
  have h1 : a ≤ Real.exp ((a ^ 2 - 1) / 2) := by
    have := Real.add_one_le_exp ((a ^ 2 - 1) / 2)
    nlinarith [sq_nonneg (a - 1)]
  calc a * Real.exp (-a ^ 2 / 2) ≤ Real.exp ((a ^ 2 - 1) / 2) * Real.exp (-a ^ 2 / 2) := by
        gcongr
    _ = Real.exp (-1 / 2) := by rw [← Real.exp_add]; ring_nf

/-- **Product states are nonnegative for the swap**: `∑ conj (aᵢ bⱼ) aⱼ bᵢ = |∑ conj aᵢ bᵢ|²`. -/
theorem swap_product_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ∑ i, ∑ j, star (a i * b j) * (a j * b i) = ((‖∑ i, star (a i) * b i‖ ^ 2 : ℝ) : ℂ) := by
  have h : ((‖∑ i, star (a i) * b i‖ ^ 2 : ℝ) : ℂ)
      = (∑ i, star (a i) * b i) * star (∑ i, star (a i) * b i) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  rw [h, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul', star_star]
  ring

/-- Arithmetic of the two stiffnesses, `k(2k-1)` and `k`, of `k² n + C(k,2) (b² + b†²)`, the quadratic
part of a displaced monomial `b†ᵏ bᵏ`; the expansion is not proved here. -/
theorem stiffness (k : ℕ) :
    (k : ℚ) ^ 2 + 2 * (k.choose 2 : ℚ) = k * (2 * k - 1) ∧
      (k : ℚ) ^ 2 - 2 * (k.choose 2 : ℚ) = k := by
  rw [Nat.cast_choose_two]
  constructor <;> ring

end QSL.FreeOrbit
