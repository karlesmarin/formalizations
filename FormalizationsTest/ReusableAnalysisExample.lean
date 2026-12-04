/-
Usage examples of the reusable layer, area Analysis, with the minimal import of that area: the
same code a user pastes into a file of their own project (README, section "Reusable layer").
-/
import Formalizations.Reusable.Analysis

open Formalizations.Reusable Real Set
open scoped Matrix Matrix.Norms.L2Operator
open NormedSpace QSL.Qudit
open QSL.TwoQubit (act)

/-- The zero set of a solution of `y'' = x y` is not bounded below. -/
example (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (x * f x) x) : ¬ BddBelow {x | f x = 0} := by
  rintro ⟨m, hm⟩
  obtain ⟨x, hx, h0⟩ := airy_eq_zeros_unbounded_below f f' hf hf' m
  exact absurd (hm h0) (not_le.2 hx)

/-- Glasser's integral at `a = 0`, `b = 1`: `∫_{v>0} v^{-1/2} e^{-v} dv = √π`. -/
example : ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-0 / v - 1 * v) = Real.sqrt π := by
  simpa using glasser_integral (a := 0) (b := 1) le_rfl one_pos

/-- The product of sines for `n = 6`. -/
example : ∏ k ∈ Finset.Ico (1 : ℕ) 6, 2 * Real.sin (k * π / 6) = 6 := by
  have := prod_two_sin_mul_pi_div 6 (by norm_num)
  push_cast at this
  exact this

/-- Eneström–Kakeya: `1 + z/2 + z²/3` (coefficients `1 ≥ 1/2 ≥ 1/3 > 0`) has no zero in the open
unit disc. -/
example {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) + z / 2 + z ^ 2 / 3 ≠ 0 := by
  have h := enestrom_kakeya_ne_zero (n := 2) (fun k => 1 / ((k : ℝ) + 1))
    (fun k _ => by positivity)
    (fun k _ => one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) hz
  convert h using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- Generalised Hlawka for `n = 4` vectors of `ℝ`: `d₂ + d₃ ≤ 3 (d₁ + d₄)`. -/
example (x : Fin 4 → ℝ) :
    ∑ k ∈ Finset.Icc 2 (4 - 1), ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, ‖∑ i ∈ S, x i‖
      ≤ (2 ^ (4 - 2) - 1 : ℝ) * (∑ i, ‖x i‖ + ‖∑ i, x i‖) :=
  hlawka_generalised (by norm_num) x


/-- Zieliński–Zych at `α = 1` (the Margolus–Levitin case): `0 ≤ x − π/2 + (π/2) cos x + sin x` for `x ≥ 0`. -/
example {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - π / 2 + π / 2 * Real.cos x + Real.sin x := by
  have h := zielinski_zych_inequality one_pos hx
  simpa using h

/-- Margolus–Levitin: the orthogonalization time is at least `π / (2 Ebar)` when `Ebar > 0`. -/
example {p E : ℕ → ℝ} {Ebar τ : ℝ} (hp : ∀ n, 0 ≤ p n) (hE : ∀ n, 0 ≤ E n) (hτ : 0 ≤ τ)
    (hsum : HasSum p 1) (hmean : HasSum (fun n => p n * E n) Ebar)
    (hRe : HasSum (fun n => p n * Real.cos (E n * τ)) 0)
    (hIm : HasSum (fun n => p n * Real.sin (E n * τ)) 0) (hpos : 0 < Ebar) :
    Real.pi / (2 * Ebar) ≤ τ := by
  have h := margolus_levitin hp hE hτ hsum hmean hRe hIm
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The hypotheses of Margolus–Levitin can all hold, and the bound is then attained: a two-level system
with energies `0` and `2`, equal weights, mean energy `1`, becomes orthogonal at `τ = π/2`, and
`π = 2 · 1 · (π/2)`. (Non-vacuity check.) -/
example : ∃ (p E : ℕ → ℝ) (Ebar τ : ℝ), (∀ n, 0 ≤ p n) ∧ (∀ n, 0 ≤ E n) ∧ 0 ≤ τ ∧ HasSum p 1 ∧
    HasSum (fun n => p n * E n) Ebar ∧ HasSum (fun n => p n * Real.cos (E n * τ)) 0 ∧
    HasSum (fun n => p n * Real.sin (E n * τ)) 0 ∧ Real.pi = 2 * Ebar * τ := by
  have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have hz : ∀ g : ℕ → ℝ, (∀ n, 2 ≤ n → g n = 0) → HasSum g (∑ n ∈ Finset.range 2, g n) := by
    intro g hg
    exact hasSum_sum_of_ne_finset_zero fun n hn => hg n (by simp at hn; omega)
  let p : ℕ → ℝ := fun n => if n < 2 then 1 / 2 else 0
  let E : ℕ → ℝ := fun n => if n = 1 then 2 else 0
  have hp0 : ∀ n, 2 ≤ n → p n = 0 := fun n hn => by
    simp only [p]; split_ifs with h
    · exact absurd h (by omega)
    · rfl
  refine ⟨p, E, 1, Real.pi / 2, fun n => ?_, fun n => ?_, by positivity, ?_, ?_, ?_, ?_, by ring⟩
  · simp only [p]; split_ifs <;> norm_num
  · simp only [E]; split_ifs <;> norm_num
  · convert hz p hp0 using 1
    norm_num [Finset.sum_range_succ, p]
  · convert hz (fun n => p n * E n) (fun n hn => by simp only [hp0 n hn, zero_mul]) using 1
    norm_num [Finset.sum_range_succ, p, E]
  · convert hz (fun n => p n * Real.cos (E n * (Real.pi / 2)))
      (fun n hn => by simp only [hp0 n hn, zero_mul]) using 1
    norm_num [Finset.sum_range_succ, p, E, hpi]
  · convert hz (fun n => p n * Real.sin (E n * (Real.pi / 2)))
      (fun n hn => by simp only [hp0 n hn, zero_mul]) using 1
    norm_num [Finset.sum_range_succ, p, E, hpi]

/-- A distribution with unit mean absolute energy deviation needs at least one unit of time. -/
example {p E : ℕ → ℝ} {Ebar τ : ℝ} (hp : ∀ n, 0 ≤ p n) (hτ : 0 ≤ τ) (hsum : HasSum p 1)
    (hdev : HasSum (fun n => p n * |E n - Ebar|) 1)
    (horth : HasSum (fun n => (p n : ℂ) * Complex.exp ((-(E n * τ) : ℝ) * Complex.I)) 0) :
    1 ≤ τ := by
  simpa only [one_mul] using mandelstam_tamm_L1 hp hτ hsum hdev horth

open MeasureTheory ProbabilityTheory in
/-- The kurtosis bound for a Gaussian variance mixture. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : MemLp (fun v : ℝ => v) 2 μ) (h₀ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hmean : 0 < ∫ v, v ∂μ) :
    3 ≤ (∫ ω, (Real.sqrt ω.1 * ω.2) ^ 4 ∂(μ.prod (gaussianReal 0 1))) /
      (∫ ω, (Real.sqrt ω.1 * ω.2) ^ 2 ∂(μ.prod (gaussianReal 0 1))) ^ 2 :=
  (variance_mixture_kurtosis_identity μ h₂ h₀ hmean).2.2

/-- Euler's reflection formula gives a closed form at its fixed point `1/2`. -/
example : Dilog.Li₂ (1 / 2) = π ^ 2 / 12 - Real.log (1 / 2) ^ 2 / 2 := by
  have h := Li₂_add_Li₂_one_sub (x := 1 / 2) (by norm_num [Set.mem_Ioo])
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_two] at h
  linarith

/-- Landen's identity relates the real dilogarithm at `1/3` and `-1/2`. -/
example : Dilog.Li₂ (1 / 3) + Dilog.Li₂ (-1 / 2) = -Real.log (2 / 3) ^ 2 / 2 := by
  have h := Li₂_landen (x := 1 / 3) (by norm_num [Set.mem_Ioo])
  rw [show (1 / 3 : ℝ) / (1 / 3 - 1) = -1 / 2 by norm_num,
    show 1 - (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
  exact h

/-- The value at `-1/2` in terms of the values at `1/4` and `1/2`. -/
example : Dilog.Li₂ (-1 / 2) = Dilog.Li₂ (1 / 4) / 2 - Dilog.Li₂ (1 / 2) := by
  have h := Li₂_sq (x := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h
  rw [neg_div]
  linarith

/-- The Rogers five-term relation at `x = y = 1/2`. -/
example : 2 * Dilog.rogersL (1 / 2) = Dilog.rogersL (1 / 4) + 2 * Dilog.rogersL (1 / 3) := by
  have h := rogersL_fiveterm (x := 1 / 2) (y := 1 / 2)
    (by norm_num [Set.mem_Ioo]) (by norm_num [Set.mem_Ioo])
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / (1 - 1 / 2 * (1 / 2)) = 1 / 3 by norm_num,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h
  linarith

/-- Catalan's constant is the imaginary part of the complex dilogarithm at `i`. -/
example : (Dilog.Li₂c Complex.I).im = Dilog.catalanConst := by
  rw [Li₂c_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im]
  simp

/-- R0085: `gate_time_ge_eigenphase_gap` turns a certified eigenphase gap into a
lower bound on total gate time when the width Ω is positive. -/
example {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : ℝ) (hΩpos : 0 < Ω) (steps : List (ℝ × ℝ × Matrix n n ℂ))
    (hτ : ∀ s ∈ steps, 0 ≤ s.1) (hH : ∀ s ∈ steps, s.2.2.IsHermitian)
    (hΩ : ∀ s ∈ steps, ‖s.2.2 - (s.2.1 : ℂ) • (1 : Matrix n n ℂ)‖ ≤ Ω / 2)
    (ω : ℂ) (G : Matrix n n ℂ)
    (hUG : (steps.map fun s => exp ((-(s.1 : ℂ) * Complex.I) • s.2.2)).prod = ω • G)
    (ej ek : EuclideanSpace ℂ n) (hj : ‖ej‖ = 1) (hk : ‖ek‖ = 1)
    (hjk : inner ℂ ej ek = 0) (φj φk : ℝ)
    (hGj : act G ej = Complex.exp (φj * Complex.I) • ej)
    (hGk : act G ek = Complex.exp (φk * Complex.I) • ek)
    (hgap : |φj - φk| ≤ Real.pi) :
    |φj - φk| / Ω ≤ (steps.map Prod.fst).sum := by
  apply (div_le_iff₀ hΩpos).2
  simpa only [mul_comm] using
    gate_time_ge_eigenphase_gap Ω steps hτ hH hΩ ω G hUG ej ek hj hk hjk
      φj φk hGj hGk hgap

/-- The point `φ a − b / φ` lies on the line through the two inflection points of a quartic
(McMullin). -/
example (p : Polynomial ℝ) (hp : p.natDegree = 4) (a b : ℝ) (hab : a ≠ b)
    (ha : (Polynomial.derivative (Polynomial.derivative p)).eval a = 0)
    (hb : (Polynomial.derivative (Polynomial.derivative p)).eval b = 0) :
    p.eval (Real.goldenRatio * a - b / Real.goldenRatio) =
      p.eval a + (p.eval b - p.eval a) / (b - a) *
        (Real.goldenRatio * a - b / Real.goldenRatio - a) :=
  (line_inter_iff p hp a b hab ha hb _).2 (Or.inr (Or.inr (Or.inl rfl)))

/-- A distribution with energy variance `1` needs at least one unit of time (weak Mandelstam–Tamm). -/
example {p E : ℕ → ℝ} {Ebar τ : ℝ} (hp : ∀ n, 0 ≤ p n) (hτ : 0 ≤ τ) (hsum : HasSum p 1)
    (hdev : Summable fun n => p n * |E n - Ebar|)
    (hvar : HasSum (fun n => p n * (E n - Ebar) ^ 2) 1)
    (horth : HasSum (fun n => (p n : ℂ) * Complex.exp ((-(E n * τ) : ℝ) * Complex.I)) 0) :
    1 ≤ τ := by
  simpa only [Real.sqrt_one, one_mul] using mandelstam_tamm_weak hp hτ hsum hdev hvar horth

/-- The Fejér–Jackson inequality for `M = 3` at `θ = 1`: `sin 1 + sin 2 / 2 + sin 3 / 3 > 0`. -/
example : 0 < Real.sin 1 + Real.sin 2 / 2 + Real.sin 3 / 3 := by
  have h := fejer_jackson_sum_pos 3 (by norm_num) (θ := 1) one_pos (by linarith [Real.pi_gt_three])
  simp only [Dilog.fejerSum, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith
