/-
Usage example of the reusable layer, area NumberTheory, with the minimal import of that area: the
same code a user pastes into a file of their own project (README, section "Reusable layer").
-/
import Formalizations.Reusable.NumberTheory

open Formalizations.Reusable

/-- Wolstenholme as a divisibility: `p³ ∣ C(2p, p) − 2` in `ℤ` for every prime `p ≥ 5`. -/
example (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ (Nat.choose (2 * p) p : ℤ) - 2 := by
  have h := Nat.modEq_iff_dvd.1 (wolstenholme_choose_modEq p hp h5).2.symm
  push_cast at h
  exact h

/-- Touchard at `n = 0`: `B(p) ≡ 2 (mod p)` for every prime `p`. -/
example (p : ℕ) [Fact p.Prime] : ((p.bell : ℕ) : ZMod p) = 2 := by
  have h := touchard_bell_add_prime p 0
  simp only [zero_add, Nat.bell_zero, Nat.bell_one, Nat.cast_one] at h
  rw [h]; norm_num

/-- Dedekind reciprocity at `h = k = 1`: `s(1, 1) + s(1, 1) = 0`. -/
example : DedekindSum.ded 1 1 + DedekindSum.ded 1 1 = 0 := by
  have h := ded_reciprocity (h := 1) (k := 1) (by norm_num) one_pos one_pos
  norm_num at h
  rw [h]; norm_num

/-- `τ ∗ φ = σ` at `n = 6`: `2 + 4 + 2 + 4 = 12`. -/
example : ∑ d ∈ (6 : ℕ).divisors, d.divisors.card * Nat.totient (6 / d) = ∑ d ∈ (6 : ℕ).divisors, d :=
  sum_card_divisors_mul_totient 6

/-- `reverse_cyclotomic` at `n = 6`: the sixth cyclotomic polynomial is palindromic. -/
example : (Polynomial.cyclotomic 6 ℝ).reverse = Polynomial.cyclotomic 6 ℝ :=
  reverse_cyclotomic 6 (by decide)

/-- There is a positive period for the Fibonacci sequence modulo 10. -/
example : ∃ period, 0 < period ∧ ∀ n, Nat.fib (n + period) ≡ Nat.fib n [MOD 10] :=
  exists_fib_modEq_period 10 (by decide)

/-- Every positive period modulo 10 is divisible by two. -/
example (period : ℕ) (hpos : 0 < period)
    (hper : ∀ n, Nat.fib (n + period) ≡ Nat.fib n [MOD 10]) : 2 ∣ period :=
  even_iff_two_dvd.mp (even_of_fib_modEq_period 10 (by decide) period hpos hper)

/-- The prime 5 divides `F₅`, by the vanishing of the Legendre symbol. -/
example : (Nat.fib 5 : ZMod 5) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [fib_prime_eq_legendreSym, (legendreSym.eq_zero_iff 5 5).mpr (by decide), Int.cast_zero]

/-- The odd indices which divide their associated Fibonacci sums form an infinite set. -/
example : {k : ℕ | Odd k ∧ k ∣ (∑ i ∈ Finset.Icc 1 k, Nat.fib i)}.Infinite :=
  flynn_connolly.2

/-- Doubling sends some point of the cyclic interval `{0, 1}` modulo 5 outside the interval. -/
example : ∃ x : ZMod 5, x.val < 2 ∧ 2 ≤ ((2 : ZMod 5) * x).val := by
  let a : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  have h := amiot_interval (n := 5) (k := 2) (by decide) (by decide) 0 a (by decide) (by decide)
  push Not at h
  simpa [a] using h

/-- Every coefficient of the cyclotomic polynomial `Φ₁₅` is `-1`, `0` or `1` (Migotti). -/
example (k : ℕ) : (Polynomial.cyclotomic (3 * 5) ℤ).coeff k ∈ ({-1, 0, 1} : Set ℤ) :=
  coeff_cyclotomic_mul_mem 3 5 (by norm_num) (by norm_num) (by norm_num) k

/-- On the real axis of the Gaussian integers there is a point at squared distance greater than
`100` from every Gaussian prime (Gethner–Wagon–Wick). -/
example : ∃ t : ℤ, ∀ π : GaussianInt, Prime π →
    ((100 : ℕ) : ℤ) < ((0 : GaussianInt) + t * (1 - 0) - π).norm :=
  exists_far_from_primes_on_line 0 1 zero_ne_one 100

/-- Willans' formula gives a real number at least `2` for every `n ≥ 1`, since the `n`-th prime is
at least `2`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ≤ 1 + ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        (⌊((n : ℝ) / ∑ j ∈ Finset.Icc (1 : ℕ) i,
            (⌊Real.cos (Real.pi * (((j - 1).factorial : ℝ) + 1) / j) ^ 2⌋ : ℝ)) ^ ((1 : ℝ) / n)⌋ : ℝ) := by
  have h := nth_prime_eq n hn
  have h2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime _).two_le
  linarith

/-- Legendre's sieve at `x = 1`: the Möbius sum over the divisors of the primorial of `1` is `1`. -/
example : ∑ d ∈ (primorial (Nat.sqrt 1)).divisors,
    ArithmeticFunction.moebius d * ((1 / d : ℕ) : ℤ) = 1 := by
  have h := primeCounting_sub_add_one 1 le_rfl
  rw [← h]
  decide +kernel

/-- Over `𝔽₂` there are exactly two coprime pairs of monic linear polynomials. -/
example : Nat.card {t : Fin 2 → Polynomial (ZMod 2) //
    (∀ i, (t i).Monic ∧ (t i).natDegree = 1) ∧
      ∀ d : Polynomial (ZMod 2), (∀ i, d ∣ t i) → IsUnit d} = 2 := by
  have h := card_coprime_tuples (ZMod 2) 2 (by norm_num) (fun _ => 1) (fun _ => le_rfl)
  simp only [ZMod.card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at h
  simpa using h

/-- Lamé: Euclid's algorithm on `(x, 8)` takes at most `5` steps for every `x` (`8` has one decimal
digit). -/
example (x : ℕ) : Lame.euclidSteps x 8 ≤ 5 := by
  have h := (lame_fib_euclidSteps_le x 8 (by norm_num)).2
  have hd : (Nat.digits 10 8).length = 1 := by norm_num
  omega

/-- `Catalan(5) = 42 ≡ 2 (mod 5)`. -/
example : (catalan 5 : ZMod 5) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact catalan_prime_zmod 5

/-- `D(5) = 44 ≡ −1 (mod 5)`. -/
example : ((numDerangements 5 : ℤ) : ZMod 5) = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact numDerangements_prime_zmod 5

/-- If `7` is a gap of `⟨A⟩` and there are finitely many gaps, the genus is at least `4`. -/
example (A : Set ℕ) (hfin : (P3a.gaps A).Finite) (h7 : 7 ∉ AddSubmonoid.closure A) :
    4 ≤ P3a.genus A := by
  have h := gap_le_two_mul_genus_sub_one A hfin h7
  omega
