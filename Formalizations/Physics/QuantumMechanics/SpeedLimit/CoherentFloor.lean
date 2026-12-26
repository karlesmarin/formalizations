/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.LabFrame
public import Formalizations.Physics.QuantumMechanics.SpeedLimit.LadderFloor
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The driven oscillator with a bounded correction: a floor from the Schrödinger equation

On `ℓ²(ℕ)` let `H(t) = ω n + u(t) (a + a†) + B(t)`, with `u` continuous of any size and `B(t)`
bounded and symmetric. The unbounded part is built on the domain of `n`; a coherent state driven by
it stays coherent, with an explicit solution. So the floors hold for any solution of the Schrödinger
equation that stays in the domain of `n` and starts in a coherent state, with nothing assumed about
propagators; that such a solution exists is assumed. If `‖B(t)‖ ≤ J`, reaching an odd state with
overlap at least `1 - e` takes `J T ≥ π/4 - arccos (1 - e)`. If `B = g(n)` is diagonal and constant
in time, with `|g(n) - m| ≤ D`, reaching the first level takes
`D T ≥ arccos (e^{-1/2}) - arccos (1 - e)`. The controls are continuous; a Kerr term is not bounded,
so this does not apply to it.

## Main results

* `QSL.CoherentFloor.inner_coh`: for `coh z n = zⁿ / √n!` (not normalised), `⟨coh z, coh z'⟩ = exp (z̄ z')`
* `QSL.CoherentFloor.exists_free`: A coherent state driven linearly stays coherent
* `QSL.CoherentFloor.ladder_floor`: floor for the first level, harmonic ladder with a bounded diagonal correction `g(n)`
* `QSL.CoherentFloor.odd_floor`: floor for any odd target, oscillator with any bounded symmetric `B(t)`
* `QSL.CoherentFloor.parity_level1`: the first level is odd, so odd targets exist

## References

* K. Beauchard, J.-M. Coron, H. Teismann, *Minimal time for the bilinear control of Schrödinger
  equations*, Syst. Control Lett. 71 (2014) 1–6 (a minimal time for Gaussian initial states).
-/

@[expose] public section

noncomputable section

open QSL.Qudit QSL.FreeOrbit QSL.LabFrame QSL.LadderFloor Complex
open scoped ENNReal lp Nat

namespace QSL.CoherentFloor

/-! ### Square-summable sequences -/

lemma mem_of_norm {f : ℕ → ℂ} (h : Summable fun n => ‖f n‖) : Memℓp f 2 :=
  Memℓp.of_exponent_ge (q := 1) ((memℓp_gen_iff (by norm_num)).2 (by simpa using h))
    (by norm_num)

lemma summable_pow_div_sqrt {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ => R ^ n / Real.sqrt n ! := by
  have h1 : Summable fun n : ℕ => (4 * R ^ 2) ^ n / (n ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (4 * R ^ 2)).summable
  have h2 : Summable fun n : ℕ => (1 / 4 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have e1 : ((2 * R) ^ n / Real.sqrt n !) ^ 2 = (4 * R ^ 2) ^ n / (n ! : ℝ) := by
    rw [div_pow, Real.sq_sqrt hf.le, ← pow_mul, mul_comm n 2, pow_mul]
    congr 2
    ring
  have e2 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have e3 : R ^ n / Real.sqrt n ! = (2 * R) ^ n / Real.sqrt n ! * (1 / 2 : ℝ) ^ n := by
    rw [div_mul_eq_mul_div, ← mul_pow]
    congr 2
    ring
  rw [← e1, ← e2, e3]
  nlinarith [sq_nonneg ((2 * R) ^ n / Real.sqrt n ! - (1 / 2 : ℝ) ^ n),
    sq_nonneg ((2 * R) ^ n / Real.sqrt n !), sq_nonneg ((1 / 2 : ℝ) ^ n)]

lemma nat_mul_pow_le {r S : ℝ} (h0 : 0 ≤ r) (h : r ≤ S) (hS : 1 ≤ S) (n : ℕ) :
    n * r ^ (n - 1) ≤ (2 * S) ^ n := by
  have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have h2 : r ^ (n - 1) ≤ S ^ n :=
    (pow_le_pow_left₀ h0 h _).trans (pow_le_pow_right₀ hS (Nat.sub_le n 1))
  rw [mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma nat_mul_pow_le' {r S : ℝ} (h0 : 0 ≤ r) (h : r ≤ S) (n : ℕ) :
    n * r ^ n ≤ (2 * S) ^ n := by
  have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  rw [mul_pow]
  exact mul_le_mul h1 (pow_le_pow_left₀ h0 h _) (by positivity) (by positivity)

/-- `1 / √n!`. -/
def s (n : ℕ) : ℂ := ((Real.sqrt n ! : ℝ) : ℂ)⁻¹

lemma norm_s (n : ℕ) : ‖s n‖ = (Real.sqrt n !)⁻¹ := by
  rw [s, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma s_succ (n : ℕ) : ((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) * s (n + 1) = s n := by
  have h1 : ((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).ne'
  rw [s, s, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
    mul_inv, mul_inv_cancel_left₀ h1]

lemma sqrt_mul_sqrt (n : ℕ) :
    ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-! ### Coherent vectors -/

/-- `coh z n = zⁿ / √n!`. -/
def coh (z : ℂ) : L := ⟨fun n => z ^ n * s n, mem_of_norm (by
  simpa only [norm_mul, norm_pow, norm_s, div_eq_mul_inv] using
    summable_pow_div_sqrt (norm_nonneg z))⟩

/-- Its derivative in `z`. -/
def dcoh (z : ℂ) : L := ⟨fun n => n * z ^ (n - 1) * s n, mem_of_norm (by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_pow_div_sqrt (R := 2 * (‖z‖ + 1)) (by positivity))
  rw [norm_mul, norm_mul, norm_pow, norm_s, Complex.norm_natCast, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (nat_mul_pow_le (norm_nonneg z) (by linarith) (by linarith [norm_nonneg z]) n)
    (by positivity))⟩

lemma coh_apply (z : ℂ) (n : ℕ) : coh z n = z ^ n * s n := rfl
lemma dcoh_apply (z : ℂ) (n : ℕ) : dcoh z n = n * z ^ (n - 1) * s n := rfl

theorem hasDerivAt_coh (z : ℂ) : HasDerivAt coh (dcoh z) z := by
  have hsum : ∀ y, HasSum (fun n => (lp.single 2 n (y ^ n * s n) : L)) (coh y) :=
    fun y => lp.hasSum_single (by norm_num) (coh y)
  have hsum' : HasSum (fun n => (lp.single 2 n (n * z ^ (n - 1) * s n) : L)) (dcoh z) :=
    lp.hasSum_single (by norm_num) (dcoh z)
  have h := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) (‖z‖ + 1)) (y₀ := z) (y := z)
    (u := fun n : ℕ => (2 * (‖z‖ + 1)) ^ n / Real.sqrt n !)
    (g := fun n y => (lp.single 2 n (y ^ n * s n) : L))
    (g' := fun n y => (lp.single 2 n (n * y ^ (n - 1) * s n) : L))
    (summable_pow_div_sqrt (by positivity)) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun n y _ => ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n).hasFDerivAt.comp_hasDerivAt
      y ((hasDerivAt_pow n y).mul_const (s n))))
    (fun n y hy => by
      rw [lp.norm_single (by norm_num), norm_mul, norm_mul, norm_pow, norm_s, Complex.norm_natCast,
        div_eq_mul_inv]
      rw [mem_ball_zero_iff] at hy
      exact mul_le_mul_of_nonneg_right
        (nat_mul_pow_le (norm_nonneg y) hy.le (by linarith [norm_nonneg z]) n) (by positivity))
    (by simp) (hsum z).summable (by simp)
  rw [hsum'.tsum_eq] at h
  convert h using 1
  funext y
  exact (hsum y).tsum_eq.symm

/-- `⟨coh z, coh z'⟩ = exp (z̄ z')`. -/
theorem inner_coh (z z' : ℂ) : inner ℂ (coh z) (coh z') = cexp (star z * z') := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (coh z) (coh z')
  have h2 := NormedSpace.expSeries_div_hasSum_exp (star z * z')
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique (h2.congr_fun ?_)
  intro n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have e : s n * s n = ((n ! : ℕ) : ℂ)⁻¹ := by
    rw [s, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hf.le, Complex.ofReal_natCast]
  have e' : (starRingEnd ℂ) (s n) = s n := by rw [s, map_inv₀, Complex.conj_ofReal]
  rw [RCLike.inner_apply, coh_apply, coh_apply, map_mul, map_pow, e', div_eq_mul_inv, ← e, mul_pow,
    Complex.star_def]
  ring

/-! ### The oscillator on the domain of `n` -/

/-- The domain of the number operator. -/
def dom : Submodule ℂ L where
  carrier := {v | Memℓp (fun n : ℕ => (n : ℂ) * v n) 2}
  add_mem' {u v} hu hv := by
    have h : Memℓp (fun n : ℕ => (n : ℂ) * (u + v) n) 2 := by
      convert hu.add hv using 1
      funext n
      exact mul_add _ _ _
    exact h
  zero_mem' := by
    have h : Memℓp (fun n : ℕ => (n : ℂ) * (0 : L) n) 2 := by
      convert zero_memℓp (E := fun _ : ℕ => ℂ) (p := 2) using 1
      funext n
      exact mul_zero _
    exact h
  smul_mem' c v hv := by
    have h : Memℓp (fun n : ℕ => (n : ℂ) * (c • v) n) 2 := by
      convert hv.const_smul c using 1
      funext n
      exact mul_left_comm _ _ _
    exact h

/-- The number operator. -/
def num : dom →ₗ[ℂ] L where
  toFun v := ⟨fun n => (n : ℂ) * (v : L) n, v.2⟩
  map_add' u v := by ext n; exact mul_add _ _ _
  map_smul' c v := by ext n; exact mul_left_comm _ _ _

lemma num_apply (v : dom) (n : ℕ) : num v n = (n : ℂ) * (v : L) n := rfl

lemma sqrt_succ_le (n : ℕ) : Real.sqrt (n + 1 : ℕ) ≤ (n + 1 : ℕ) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  nlinarith

lemma norm_sqrt_mul (n : ℕ) (z : ℂ) :
    ‖((Real.sqrt n : ℝ) : ℂ) * z‖ = Real.sqrt n * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The lowering operator `(a v) n = √(n+1) v (n+1)`. -/
def lower : dom →ₗ[ℂ] L where
  toFun v := ⟨fun n => ((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) * (v : L) (n + 1), by
    refine (memℓp_gen_iff LadderFloor.two_pos').2 ?_
    have h := (summable_nat_add_iff 1).2 ((memℓp_gen_iff LadderFloor.two_pos').1 v.2)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    rw [norm_sqrt_mul, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (sqrt_succ_le n) (norm_nonneg _)⟩
  map_add' u v := by ext n; exact mul_add _ _ _
  map_smul' c v := by ext n; exact mul_left_comm _ _ _

/-- The raising operator `(a† v) n = √n v (n-1)`. -/
def raise : dom →ₗ[ℂ] L where
  toFun v := ⟨fun n => ((Real.sqrt n : ℝ) : ℂ) * (v : L) (n - 1), by
    refine (memℓp_gen_iff LadderFloor.two_pos').2 ((summable_nat_add_iff 1).1 ?_)
    have h := (memℓp_gen_iff LadderFloor.two_pos').1 (v.2.add (lp.memℓp (v : L)))
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    have e : ((fun n : ℕ => (n : ℂ) * (v : L) n) + ⇑(v : L)) n = ((n + 1 : ℕ) : ℂ) * (v : L) n := by
      rw [Pi.add_apply]; push_cast; ring
    rw [e, norm_sqrt_mul, norm_mul, Complex.norm_natCast, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (sqrt_succ_le n) (norm_nonneg _)⟩
  map_add' u v := by ext n; exact mul_add _ _ _
  map_smul' c v := by ext n; exact mul_left_comm _ _ _

lemma lower_apply (v : dom) (n : ℕ) :
    lower v n = ((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) * (v : L) (n + 1) := rfl
lemma raise_apply (v : dom) (n : ℕ) :
    raise v n = ((Real.sqrt n : ℝ) : ℂ) * (v : L) (n - 1) := rfl

lemma num_symm (u v : dom) : inner ℂ (num u) (v : L) = inner ℂ (u : L) (num v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [num_apply, num_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_natCast]
  ring

lemma lower_raise (u v : dom) : inner ℂ (lower u) (v : L) = inner ℂ (u : L) (raise v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    (lp.summable_inner (𝕜 := ℂ) (u : L) (raise v)).tsum_eq_zero_add]
  have h0 : inner ℂ ((u : L) 0) (raise v 0) = 0 := by
    rw [raise_apply]; simp
  rw [h0, zero_add]
  refine tsum_congr fun n => ?_
  rw [lower_apply, raise_apply, Nat.add_sub_cancel, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  ring

lemma raise_lower (u v : dom) : inner ℂ (raise u) (v : L) = inner ℂ (u : L) (lower v) := by
  rw [← inner_conj_symm, ← lower_raise, inner_conj_symm]

/-- The free part: oscillator and linear drive, `ω n + u (a + a†)`. -/
def free (ω : ℝ) (u : ℝ → ℝ) (t : ℝ) : dom →ₗ[ℂ] L :=
  (ω : ℂ) • num + (u t : ℂ) • (raise + lower)

lemma free_apply (ω : ℝ) (u : ℝ → ℝ) (t : ℝ) (v : dom) :
    free ω u t v = (ω : ℂ) • num v + (u t : ℂ) • (raise v + lower v) := rfl

theorem free_symm (ω : ℝ) (u : ℝ → ℝ) (t : ℝ) (v w : dom) :
    inner ℂ (free ω u t v) (w : L) = inner ℂ (v : L) (free ω u t w) := by
  rw [free_apply, free_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_add_left, inner_add_right, num_symm, lower_raise,
    raise_lower, Complex.conj_ofReal, Complex.conj_ofReal, add_comm (inner ℂ (v : L) (lower w))]

/-- Coherent vectors are in the domain. -/
def cohDom (z : ℂ) : dom := ⟨coh z, by
  have h : Memℓp (fun n : ℕ => (n : ℂ) * (z ^ n * s n)) 2 := by
    refine mem_of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_pow_div_sqrt (R := 2 * ‖z‖) (by positivity)))
    rw [← mul_assoc, norm_mul, norm_mul, norm_pow, norm_s, Complex.norm_natCast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (nat_mul_pow_le' (norm_nonneg z) le_rfl n) (by positivity)
  exact h⟩

lemma num_coh (z : ℂ) : num (cohDom z) = z • dcoh z := by
  ext n
  change (n : ℂ) * (z ^ n * s n) = z * (n * z ^ (n - 1) * s n)
  cases n with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring

lemma raise_coh (z : ℂ) : raise (cohDom z) = dcoh z := by
  ext n
  change ((Real.sqrt n : ℝ) : ℂ) * (z ^ (n - 1) * s (n - 1)) = n * z ^ (n - 1) * s n
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, ← s_succ k, ← sqrt_mul_sqrt (k + 1)]
    ring

lemma lower_coh (z : ℂ) : lower (cohDom z) = z • coh z := by
  ext n
  change ((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) * (z ^ (n + 1) * s (n + 1)) = z * (z ^ n * s n)
  rw [← s_succ n, pow_succ]
  ring

/-! ### A driven coherent state stays coherent -/

theorem solves_free (ω : ℝ) (u : ℝ → ℝ) {α c : ℝ → ℂ}
    (hα : ∀ t, HasDerivAt α (-(I * (ω * α t + u t))) t)
    (hc : ∀ t, HasDerivAt c (-(I * (u t * α t)) * c t) t) :
    Solves dom (free ω u) (fun t => c t • cohDom (α t)) := by
  refine ⟨free_symm ω u, fun t => ?_⟩
  have h1 : HasDerivAt (fun r => coh (α r)) ((-(I * (ω * α t + u t))) • dcoh (α t)) t :=
    (hasDerivAt_coh (α t)).scomp t (hα t)
  have h2 := (hc t).smul h1
  have e : (fun r => ((c r • cohDom (α r) : dom) : L)) = fun r => c r • coh (α r) := rfl
  rw [e]
  have h3 := h2.congr_deriv (g' := -(I • free ω u t (c t • cohDom (α t)))) (by
    rw [map_smul, free_apply, num_coh, raise_coh, lower_coh]
    module)
  exact h3

/-- The displacement at time `t`. -/
def alpha (ω : ℝ) (u : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  cexp (-(I * ω) * t) * (z - I * ∫ r in (0 : ℝ)..t, (u r : ℂ) * cexp (I * ω * r))

lemma hasDerivAt_exp_mul (k : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => cexp (k * r)) (cexp (k * t) * k) t := by
  have h : HasDerivAt (fun r : ℝ => k * (r : ℂ)) k t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k
  exact h.cexp

lemma hasDerivAt_alpha (ω : ℝ) {u : ℝ → ℝ} (hu : Continuous u) (z : ℂ) (t : ℝ) :
    HasDerivAt (alpha ω u z) (-(I * (ω * alpha ω u z t + u t))) t := by
  have hcont : Continuous fun r : ℝ => (u r : ℂ) * cexp (I * ω * r) := by fun_prop
  have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h2 := (hasDerivAt_exp_mul (-(I * ω)) t).mul ((h1.const_mul I).const_sub z)
  have e : cexp (-(I * ω) * t) * cexp (I * ω * t) = 1 := by
    rw [← Complex.exp_add]
    have : -(I * (ω : ℂ)) * t + I * ω * t = 0 := by ring
    rw [this, Complex.exp_zero]
  refine h2.congr_deriv ?_
  simp only [alpha]
  linear_combination (-(I * u t)) * e

/-- Coherent states: unit multiples of coherent vectors. -/
def coherentStates : Set L := {w | ‖w‖ = 1 ∧ ∃ c z : ℂ, w = c • coh z}

/-- **A coherent state driven linearly stays coherent.** -/
theorem exists_free (ω : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {g : dom}
    (hg : (g : L) ∈ coherentStates) :
    ∃ w : ℝ → dom, Solves dom (free ω u) w ∧ w 0 = g ∧ ∀ t, (w t : L) ∈ coherentStates := by
  obtain ⟨hn, c, z, hz⟩ := hg
  have hα := hasDerivAt_alpha ω hu z
  have hcα : Continuous (alpha ω u z) :=
    continuous_iff_continuousAt.2 fun t => (hα t).continuousAt
  have hcont : Continuous fun r : ℝ => -(I * (u r * alpha ω u z r)) := by fun_prop
  let k : ℝ → ℂ := fun t => cexp (∫ r in (0 : ℝ)..t, -(I * (u r * alpha ω u z r))) * c
  have hk : ∀ t, HasDerivAt k (-(I * (u t * alpha ω u z t)) * k t) t := by
    intro t
    have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    convert (h1.cexp).mul_const c using 1
    simp only [k]
    ring
  have hs := solves_free ω u hα hk
  have h0 : k 0 • cohDom (alpha ω u z 0) = g := by
    apply Subtype.ext
    rw [hz]
    simp [k, alpha, cohDom]
  refine ⟨_, hs, h0, fun t => ⟨?_, k t, alpha ω u z t, rfl⟩⟩
  rw [hs.norm_eq, h0, hn]

/-! ### Overlaps -/

lemma norm_sq_mul_exp {c z : ℂ} (h : ‖c • coh z‖ = 1) : ‖c‖ ^ 2 * Real.exp (‖z‖ ^ 2) = 1 := by
  have h1 : inner ℂ (coh z) (coh z) = ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [inner_coh, Complex.star_def, Complex.conj_mul', Complex.ofReal_exp]
    push_cast; rfl
  have h2 : ‖coh z‖ ^ 2 = Real.exp (‖z‖ ^ 2) := by
    rw [@norm_sq_eq_re_inner ℂ, h1]
    exact Complex.ofReal_re _
  rw [← h2, ← mul_pow, ← norm_smul, h, one_pow]

theorem norm_inner_level1_le {w : L} (hw : w ∈ coherentStates) :
    ‖inner ℂ level1 w‖ ≤ Real.exp (-1 / 2) := by
  obtain ⟨hn, c, z, rfl⟩ := hw
  have h := norm_sq_mul_exp hn
  have hc : ‖c‖ = Real.exp (-‖z‖ ^ 2 / 2) := by
    refine (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [← Real.exp_nat_mul, eq_div_of_mul_eq (Real.exp_pos _).ne' h, one_div, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have e : ‖inner ℂ level1 (c • coh z)‖ = ‖z‖ * Real.exp (-‖z‖ ^ 2 / 2) := by
    rw [level1, lp.inner_single_left, RCLike.inner_apply]
    change ‖c * (z ^ 1 * s 1) * _‖ = _
    simp [norm_s, hc, mul_comm]
  rw [e]
  exact mul_exp_neg_sq_le ‖z‖

lemma sign_bound (n : ℕ) : |((-1 : ℝ)) ^ n| ≤ 1 := by simp

/-- The parity `(P v) n = (-1)ⁿ v n`. -/
def parity : L →ₗ[ℂ] L := diagonal (fun n => (-1 : ℝ) ^ n) 1 sign_bound

lemma parity_parity (v : L) : parity (parity v) = v := by
  ext n
  change (((-1 : ℝ) ^ n : ℝ) : ℂ) * ((((-1 : ℝ) ^ n : ℝ) : ℂ) * v n) = v n
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow]
  simp

lemma parity_coh (z : ℂ) : parity (coh z) = coh (-z) := by
  ext n
  change (((-1 : ℝ) ^ n : ℝ) : ℂ) * (z ^ n * s n) = (-z) ^ n * s n
  rw [neg_pow]
  push_cast
  ring

theorem parity_nonneg {w : L} (hw : w ∈ coherentStates) : 0 ≤ (inner ℂ w (parity w)).re := by
  obtain ⟨_, c, z, rfl⟩ := hw
  have e : inner ℂ (c • coh z) (parity (c • coh z))
      = ((‖c‖ ^ 2 * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [map_smul, parity_coh, inner_smul_left, inner_smul_right, inner_coh, ← mul_assoc,
      Complex.conj_mul', mul_neg, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [e, Complex.ofReal_re]
  positivity

/-! ### The floors -/

/-- `ω n + u (a + a†) + B`. -/
def full (ω : ℝ) (u : ℝ → ℝ) (B : ℝ → L →ₗ[ℂ] L) (t : ℝ) : dom →ₗ[ℂ] L :=
  free ω u t + (B t).comp dom.subtype

lemma full_apply (ω : ℝ) (u : ℝ → ℝ) (B : ℝ → L →ₗ[ℂ] L) (t : ℝ) (v : dom) :
    full ω u B t v = free ω u t v + B t v := rfl

lemma solves_of_deriv {ω : ℝ} {u : ℝ → ℝ} {B : ℝ → L →ₗ[ℂ] L}
    (hB : ∀ t v w, inner ℂ (B t v) w = inner ℂ v (B t w)) {χ : ℝ → dom}
    (hχ : ∀ t, HasDerivAt (fun r => (χ r : L)) (-(I • full ω u B t (χ t))) t) :
    Solves dom (full ω u B) χ :=
  ⟨fun t v w => by rw [full_apply, full_apply, inner_add_left, inner_add_right, free_symm, hB], hχ⟩

/-- **Harmonic ladder with a bounded correction.** `χ` solves the Schrödinger equation of
`ω n + g n + u(t) (a + a†)` and starts in a coherent state; `g` stays within `D` of `m`. Reaching the
first level with overlap at least `1 - e` takes `D T ≥ arccos (e^{-1/2}) - arccos (1 - e)`. -/
theorem ladder_floor (ω : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {g : ℕ → ℝ} {M : ℝ}
    (hg : ∀ n, |g n| ≤ M) {m D T : ℝ} (hD : 0 ≤ D) (h : ∀ n, |g n - m| ≤ D) (hT : 0 ≤ T)
    {χ : ℝ → dom} (h0 : (χ 0 : L) ∈ coherentStates)
    (hχ : ∀ t, HasDerivAt (fun r => (χ r : L))
      (-(I • full ω u (fun _ => diagonal g M hg) t (χ t))) t)
    {e : ℝ} (he : 1 - e ≤ ‖inner ℂ level1 (χ T : L)‖) :
    Real.arccos (Real.exp (-1 / 2)) - Real.arccos (1 - e) ≤ D * T := by
  obtain ⟨w, hw, hw0, hwF⟩ := exists_free ω hu h0
  exact arccos_sub_le_time (full_apply ω u _) (fun _ => diagonal_symm g M hg) (m := fun _ => m)
    hD hT (fun _ => norm_diagonal_sub_le hg hD h) hw
    (solves_of_deriv (fun _ => diagonal_symm g M hg) hχ) hw0 h0.1 norm_level1
    (norm_inner_level1_le (hwF T)) he

/-- **Oscillator with any bounded nonlinearity.** `χ` solves the Schrödinger equation of
`ω n + u(t) (a + a†) + B(t)` with `‖B(t)‖ ≤ J` and starts in a coherent state. Reaching any odd state
with overlap at least `1 - e` takes `J T ≥ π/4 - arccos (1 - e)`. -/
theorem odd_floor (ω : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {B : ℝ → L →ₗ[ℂ] L}
    (hB : ∀ t v w, inner ℂ (B t v) w = inner ℂ v (B t w)) {J T : ℝ} (hJ : 0 ≤ J)
    (hBJ : ∀ t v, ‖B t v‖ ≤ J * ‖v‖) (hT : 0 ≤ T) {χ : ℝ → dom}
    (h0 : (χ 0 : L) ∈ coherentStates)
    (hχ : ∀ t, HasDerivAt (fun r => (χ r : L)) (-(I • full ω u B t (χ t))) t)
    {t : L} (ht : ‖t‖ = 1) (hodd : parity t = -t) {e : ℝ}
    (he : 1 - e ≤ ‖inner ℂ t (χ T : L)‖) :
    Real.pi / 4 - Real.arccos (1 - e) ≤ J * T := by
  obtain ⟨w, hw, hw0, hwF⟩ := exists_free ω hu h0
  rw [← arccos_inv_sqrt_two]
  refine arccos_sub_le_time (full_apply ω u _) hB (m := fun _ => 0) hJ hT
    (fun r v => by simpa using hBJ r v) hw (solves_of_deriv hB hχ) hw0 h0.1 ht ?_ he
  rw [← Real.sqrt_inv]
  exact Real.le_sqrt_of_sq_le (by
    simpa using norm_inner_sq_le_half parity (diagonal_symm _ 1 sign_bound) parity_parity ht
      (hwF T).1 hodd (parity_nonneg (hwF T)))

/-- The first level is odd, so odd targets exist. -/
theorem parity_level1 : parity level1 = -level1 := by
  ext n
  change (((-1 : ℝ) ^ n : ℝ) : ℂ) * level1 n = -level1 n
  by_cases h : n = 1
  · subst h; simp
  · have : level1 n = 0 := lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 1 1 h
    rw [this]; simp

end QSL.CoherentFloor
