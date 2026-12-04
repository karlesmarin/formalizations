/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Formalizations.NumberTheory.Wolstenholme
public import Formalizations.Combinatorics.Enumerative.Touchard
public import Formalizations.NumberTheory.DedekindSum
public import Formalizations.NumberTheory.ArithmeticFunction.DivisorTotient
public import Formalizations.NumberTheory.Cyclotomic.ParityBounds
public import Formalizations.NumberTheory.Fibonacci.Pisano
public import Formalizations.NumberTheory.Fibonacci.FibLegendre
public import Formalizations.NumberTheory.Fibonacci.SumDivisibility
public import Formalizations.NumberTheory.SymplecticCharacterOrders.Segments
public import Formalizations.RingTheory.Polynomial.Cyclotomic.Migotti
public import Formalizations.NumberTheory.Zsqrtd.GaussianMoatLine
public import Formalizations.NumberTheory.Willans
public import Formalizations.NumberTheory.LegendreSieve
public import Formalizations.FieldTheory.Finite.PolynomialCoprimality
public import Formalizations.NumberTheory.Euclid.Lame
public import Formalizations.Combinatorics.Enumerative.PrimeCongruences
public import Formalizations.NumberTheory.NumericalSemigroup.GapBound

/-!
# Reusable layer: number theory

Stable names for archive results in number theory. Each theorem re-exposes its archive proof.

## Main results

* `Formalizations.Reusable.reverse_cyclotomic`: cyclotomic polynomials over ℝ are palindromic
  for `n ≥ 2` (archive: `CycloParity.reverse_cyclotomic`).

* `Formalizations.Reusable.sum_card_divisors_mul_totient`: the Dirichlet identity `τ ∗ φ = σ`,
  `Σ_{d ∣ n} τ(d) φ(n/d) = σ(n)` (archive: `DivisorTotient.sum_card_divisors_mul_totient`).
* `Formalizations.Reusable.ded_reciprocity`: Dedekind's reciprocity law for the Dedekind sums `s(h, k)`
  (archive: `DedekindSum.ded_reciprocity`).
* `Formalizations.Reusable.wolstenholme_choose_modEq`: Wolstenholme's theorem,
  `C(2p − 1, p − 1) ≡ 1` and `C(2p, p) ≡ 2 (mod p³)` for primes `p ≥ 5` (archive:
  `Wolstenholme.choose_modEq`).
* `Formalizations.Reusable.touchard_bell_add_prime`: Touchard's congruence for Bell numbers,
  `B(n + p) ≡ B(n) + B(n + 1) (mod p)` for every prime `p` (archive: `Touchard.bell_add_prime`).
* `Formalizations.Reusable.exists_fib_modEq_period` and
  `Formalizations.Reusable.even_of_fib_modEq_period`: Fibonacci numbers are periodic modulo every
  positive modulus, and every positive period is even for modulus greater than two.
* `Formalizations.Reusable.fib_prime_eq_legendreSym`: `F_p ≡ (5/p) (mod p)` for every prime `p`.
* `Formalizations.Reusable.flynn_connolly`: infinitely many odd `k` divide `F₁ + ⋯ + Fₖ`, with a
  family of examples constructed from Fibonacci numbers at twice or four times certain primes.
* `Formalizations.Reusable.amiot_interval`: a cyclic interval of length between `2` and `n − 2`
  cannot be preserved by multiplication by a unit other than `±1`.
* `Formalizations.Reusable.coeff_cyclotomic_mul_mem`: Migotti's theorem, the coefficients of `Φ_{pq}` are
  `-1`, `0` or `1` for distinct primes `p`, `q` (archive: `Migotti.coeff_cyclotomic_mul_mem`).
* `Formalizations.Reusable.exists_far_from_primes_on_line`: every line through two Gaussian integers has points
  arbitrarily far from every Gaussian prime (archive: `GaussianMoat.exists_far_from_primes_on_line`).
* `Formalizations.Reusable.nth_prime_eq`: Willans' formula for the `n`-th prime (archive: `Willans.nth_prime_eq`).
* `Formalizations.Reusable.primeCounting_sub_add_one`: Legendre's sieve for `π(x) − π(√x) + 1` (archive:
  `LegendreSieve.primeCounting_sub_add_one`).
* `Formalizations.Reusable.card_coprime_tuples`: the polynomial coprimality theorem over finite fields (archive:
  `PolynomialCoprimality.card_coprime_tuples`).
* `Formalizations.Reusable.lame_fib_euclidSteps_le`: Lamé's theorem, `n` steps of Euclid's algorithm on
  `(x, y)` force `F_{n+1} ≤ y`, so `n ≤ 5 ·` (decimal digits of `y`) (archive: `Lame.fib_euclidSteps_le`).
* `Formalizations.Reusable.catalan_prime_zmod`: `Catalan(p) ≡ 2 (mod p)` for every prime `p` (archive:
  `PrimeCongruences.catalan_prime`).
* `Formalizations.Reusable.numDerangements_prime_zmod`: the number of derangements satisfies
  `D(p) ≡ −1 (mod p)` for every prime `p` (archive: `PrimeCongruences.numDerangements_prime`).
* `Formalizations.Reusable.gap_le_two_mul_genus_sub_one`: every gap of a numerical semigroup is at most
  `2g − 1`, `g` the genus (archive: `P3b.gap_le_two_mul_genus_sub_one`).
-/

@[expose] public section

namespace Formalizations.Reusable

/-- **Wolstenholme's theorem (1862).** For a prime `p ≥ 5`,
`C(2p − 1, p − 1) ≡ 1 (mod p³)` and, equivalently, `C(2p, p) ≡ 2 (mod p³)`, with Mathlib's
`Nat.choose` and `Nat.ModEq`. The proof shows that the harmonic sum `Σ_{k<p} 1/k` vanishes in
`ZMod (p²)` and expands `(p − 1)! · C(2p − 1, p − 1) = Π_{k<p} (p + k)` in `ZMod (p³)`.

* Archive: `Wolstenholme.choose_modEq` (`Formalizations.NumberTheory.Wolstenholme`); the module
  cites no paper DOI of ours.
* Classical reference: J. Wolstenholme, *On certain properties of prime numbers*, Quart. J. Pure
  Appl. Math. 5 (1862) 35–39.
* Example: for `p = 5`, `C(9, 4) = 126 = 1 + 125`. -/
theorem wolstenholme_choose_modEq (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 3] ∧ Nat.choose (2 * p) p ≡ 2 [MOD p ^ 3] :=
  Wolstenholme.choose_modEq p hp h5

/-- **Touchard's congruence (1933).** For a prime `p` and every `n`, the Bell numbers (Mathlib's
`Nat.bell`) satisfy `B(n + p) = B(n) + B(n + 1)` in `ZMod p`; in particular `B(p) ≡ 2 (mod p)`. The
proof uses the umbral functional `L(Xⁿ) = B(n)` on `(ZMod p)[X]`, for which the falling factorial of
order `p` is `X^p − X`.

* Archive: `Touchard.bell_add_prime` (`Formalizations.Combinatorics.Enumerative.Touchard`); the
  module cites no paper DOI of ours.
* Classical reference: J. Touchard, *Propriétés arithmétiques de certains nombres récurrents*,
  Ann. Soc. Sci. Bruxelles A 53 (1933) 21–31.
* Example: `B(5) = 52 ≡ 2 (mod 5)`. -/
theorem touchard_bell_add_prime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((n + p).bell : ZMod p) = n.bell + (n + 1).bell :=
  Touchard.bell_add_prime p n


/-- **Dedekind reciprocity.** For coprime positive integers `h, k`, the Dedekind sums
`s(h, k) = Σ_{r<k} ((r/k)) ((hr/k))`, with the sawtooth `((x)) = x - ⌊x⌋ - 1/2` (and `0` at integers), satisfy
`s(h, k) + s(k, h) = (h² + k² + 1) / (12 h k) − 1/4`.

* Archive: `DedekindSum.ded_reciprocity` (`Formalizations.NumberTheory.DedekindSum`, with the definitions
  `DedekindSum.saw` and `DedekindSum.ded`); the module cites no paper DOI of ours.
* Classical reference: R. Dedekind, in B. Riemann, *Gesammelte mathematische Werke* (2nd ed., 1892), 466–478;
  H. Rademacher, E. Grosswald, *Dedekind Sums*, Carus Math. Monogr. 16 (1972).
* Example: `s(1, 1) + s(1, 1) = 0`. -/
theorem ded_reciprocity {h k : ℕ} (hc : Nat.Coprime h k) (hh : 0 < h) (hk : 0 < k) :
    DedekindSum.ded h k + DedekindSum.ded k h = ((h : ℚ) ^ 2 + k ^ 2 + 1) / (12 * h * k) - 1 / 4 :=
  DedekindSum.ded_reciprocity hc hh hk


/-- **The Dirichlet identity `τ ∗ φ = σ`.** For every `n`, `Σ_{d ∣ n} τ(d) φ(n/d) = σ(n)`, where `τ(d)` is the
number of divisors of `d`, `φ` Euler's totient and `σ(n)` the sum of the divisors of `n`.

* Archive: `DivisorTotient.sum_card_divisors_mul_totient` (`Formalizations.NumberTheory.ArithmeticFunction.DivisorTotient`);
  the module cites no paper DOI of ours.
* Classical reference: G. H. Hardy, E. M. Wright, *An Introduction to the Theory of Numbers*, Ch. XVI (the
  arithmetical functions φ, d and σ).
* Example: for `n = 6`, `τ(1)φ(6) + τ(2)φ(3) + τ(3)φ(2) + τ(6)φ(1) = 2 + 4 + 2 + 4 = 12 = σ(6)`. -/
theorem sum_card_divisors_mul_totient (n : ℕ) :
    ∑ d ∈ n.divisors, d.divisors.card * Nat.totient (n / d) = ∑ d ∈ n.divisors, d :=
  DivisorTotient.sum_card_divisors_mul_totient n

/-- **Cyclotomic reciprocity.** For `n ≥ 2`, reversing the coefficients of the real cyclotomic
polynomial `Φₙ` leaves it unchanged.

* Archive: `CycloParity.reverse_cyclotomic` (`Formalizations.NumberTheory.Cyclotomic.ParityBounds`).
* Classical reference: G. J. O. Jameson, *The cyclotomic polynomials*, Proposition 1.3.
* Example: `Φ₆ = X² - X + 1` is palindromic. -/
theorem reverse_cyclotomic (n : ℕ) (hn : 2 ≤ n) :
    (Polynomial.cyclotomic n ℝ).reverse = Polynomial.cyclotomic n ℝ :=
  CycloParity.reverse_cyclotomic n hn

/-- **Existence of Pisano periods.** For every positive modulus `m`, the Fibonacci sequence
has a positive period modulo `m`, valid from index zero.

* Archive: `Pisano.exists_period` (`Formalizations.NumberTheory.Fibonacci.Pisano`).
* Classical reference: D. D. Wall, *Fibonacci series modulo m*, Amer. Math. Monthly 67 (1960),
  525–532. -/
theorem exists_fib_modEq_period (m : ℕ) (hm : 0 < m) :
    ∃ period, 0 < period ∧ ∀ n, Nat.fib (n + period) ≡ Nat.fib n [MOD m] :=
  Pisano.exists_period m hm

/-- **Parity of Pisano periods.** When `m > 2`, every positive period of the Fibonacci sequence
modulo `m` is even.

* Archive: `Pisano.even_of_period` (`Formalizations.NumberTheory.Fibonacci.Pisano`).
* Classical reference: D. D. Wall, *Fibonacci series modulo m*, Amer. Math. Monthly 67 (1960),
  525–532. -/
theorem even_of_fib_modEq_period (m : ℕ) (hm : 2 < m) (period : ℕ) (hperiod : 0 < period)
    (hper : ∀ n, Nat.fib (n + period) ≡ Nat.fib n [MOD m]) : Even period :=
  Pisano.even_of_period m hm period hperiod hper

/-- **Fibonacci numbers at primes.** For every prime `p`, the Fibonacci number `F_p` equals the
Legendre symbol `(5/p)` in `ZMod p`, including `p = 2` and `p = 5`.

* Archive: `FibLegendre.fib_prime_eq_legendreSym` (`Formalizations.NumberTheory.Fibonacci.FibLegendre`).
* Classical reference: É. Lucas, *Théorie des fonctions numériques simplement périodiques*,
  Amer. J. Math. 1 (1878). -/
theorem fib_prime_eq_legendreSym (p : ℕ) [Fact p.Prime] :
    (Nat.fib p : ZMod p) = (legendreSym p 5 : ZMod p) := by
  simpa only [Int.cast_natCast] using FibLegendre.fib_prime_eq_legendreSym p

/-- **Flynn-Connolly's theorem.** For each odd prime `p` with `p ≡ 2 (mod 3)` and
`p ≡ ±2 (mod 5)`, both `F_(2p)` and `F_(4p)` are odd and satisfy `F_(k+2) ≡ 1 (mod k)`
when substituted for `k`. Infinitely many odd `k` divide `F₁ + ⋯ + Fₖ`.

* Archive: `FibonacciSumDivisibility.flynn_connolly`
  (`Formalizations.NumberTheory.Fibonacci.SumDivisibility`).
* Reference: O. Flynn-Connolly, *On the divisibility of sums of Fibonacci numbers*,
  INTEGERS 25 (2025), A87, Theorem 2 and Corollary 2. -/
theorem flynn_connolly :
    (∀ p n : ℕ, p.Prime → p % 2 = 1 → p % 3 = 2 → (p % 5 = 2 ∨ p % 5 = 3) →
      (n = 2 * p ∨ n = 4 * p) →
      Nat.fib n % 2 = 1 ∧ Nat.fib (Nat.fib n + 2) % Nat.fib n = 1) ∧
    {k : ℕ | Odd k ∧ k ∣ (∑ i ∈ Finset.Icc 1 k, Nat.fib i)}.Infinite :=
  FibonacciSumDivisibility.flynn_connolly

/-- **Amiot's interval lemma.** For `1 < k < n − 1`, some point of the cyclic interval of length
`k` starting at `c₀` leaves the interval when multiplied by any specified unit `a ≠ ±1`.
Membership in this interval is expressed by `(x - c₀).val < k`.

* Archive: `Segmentos.amiot_interval` (`Formalizations.NumberTheory.SymplecticCharacterOrders.Segments`).
* Classical reference: E. Amiot, *About the number of generators of a musical scale* (2009),
  Theorem 1. -/
theorem amiot_interval {n k : ℕ} (hk1 : 1 < k) (hk2 : k < n - 1) (c₀ : ZMod n)
    (a : (ZMod n)ˣ) (ha1 : (a : ZMod n) ≠ 1) (ha2 : (a : ZMod n) ≠ -1) :
    ¬ ∀ x : ZMod n, (x - c₀).val < k → ((a : ZMod n) * x - c₀).val < k :=
  Segmentos.amiot_interval hk1 hk2 c₀ a ha1 ha2

/-- **Migotti's theorem (1883).** For distinct primes `p ≠ q`, every coefficient of the cyclotomic
polynomial `Φ_{pq}` over `ℤ` is `-1`, `0` or `1`.

* Archive: `Migotti.coeff_cyclotomic_mul_mem` (`Formalizations.RingTheory.Polynomial.Cyclotomic.Migotti`);
  the module cites no paper DOI of ours.
* Classical reference: A. Migotti, *Zur Theorie der Kreisteilungsgleichung*, Sitzungsber. Akad. Wiss.
  Wien 87 (1883) 7–14; proof following T. Y. Lam, K. H. Leung, *On the cyclotomic polynomial Φ_pq(X)*,
  Amer. Math. Monthly 103 (1996) 562–564.
* Example: every coefficient of `Φ₁₅` is `-1`, `0` or `1`. -/
theorem coeff_cyclotomic_mul_mem (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
    (Polynomial.cyclotomic (p * q) ℤ).coeff k ∈ ({-1, 0, 1} : Set ℤ) :=
  Migotti.coeff_cyclotomic_mul_mem p q hp hq hpq k

/-- **Gethner–Wagon–Wick (1998).** Every straight line through two distinct Gaussian integers `z ≠ w`
contains Gaussian integers at arbitrarily large distance from every Gaussian prime: for every `R`
there is `t : ℤ` such that `z + t (w - z)` has squared distance (norm of the difference) greater than
`R` from every Gaussian prime.

* Archive: `GaussianMoat.exists_far_from_primes_on_line`
  (`Formalizations.NumberTheory.Zsqrtd.GaussianMoatLine`); the module cites no paper DOI of ours.
* Classical reference: E. Gethner, S. Wagon, B. Wick, *A stroll through the Gaussian primes*, Amer.
  Math. Monthly 105 (1998) 327–337.
* Example: on the real axis there is a point at squared distance greater than `100` from every
  Gaussian prime. -/
theorem exists_far_from_primes_on_line (z w : GaussianInt) (hzw : z ≠ w) (R : ℕ) :
    ∃ t : ℤ, ∀ π : GaussianInt, Prime π → (R : ℤ) < (z + t * (w - z) - π).norm :=
  GaussianMoat.exists_far_from_primes_on_line z w hzw R

/-- **Willans' formula (1964)** for the `n`-th prime (with `Nat.nth Nat.Prime (n - 1)` the `n`-th prime):
`p_n = 1 + Σ_{i=1}^{2^n} ⌊(n / Σ_{j=1}^{i} ⌊cos² (π ((j − 1)! + 1) / j)⌋)^{1/n}⌋`, in `ℝ`.

* Archive: `Willans.nth_prime_eq` (`Formalizations.NumberTheory.Willans`); the module cites no
  paper DOI of ours.
* Classical reference: C. P. Willans, *On formulae for the nth prime number*, Math. Gazette 48
  (1964) 413–415.
* Example: the right-hand side is at least `2` for every `n ≥ 1`. -/
theorem nth_prime_eq (n : ℕ) (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) =
      1 + ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        (⌊((n : ℝ) / ∑ j ∈ Finset.Icc (1 : ℕ) i,
            (⌊Real.cos (Real.pi * (((j - 1).factorial : ℝ) + 1) / j) ^ 2⌋ : ℝ)) ^ ((1 : ℝ) / n)⌋ : ℝ) :=
  Willans.nth_prime_eq n hn

/-- **Legendre's sieve.** For `x ≥ 1`,
`π(x) − π(⌊√x⌋) + 1 = Σ_{d ∣ P(⌊√x⌋)} μ(d) ⌊x/d⌋`, where `P(m)` is the primorial of `m` and `μ` the
Möbius function.

* Archive: `LegendreSieve.primeCounting_sub_add_one` (`Formalizations.NumberTheory.LegendreSieve`); the
  module cites no paper DOI of ours.
* Classical reference: A.-M. Legendre, *Essai sur la théorie des nombres*, Paris (1798; 2nd ed. 1808).
* Example: for `x = 1` the sum is `1`. -/
theorem primeCounting_sub_add_one (x : ℕ) (hx : 1 ≤ x) :
    ((Nat.primeCounting x - Nat.primeCounting (Nat.sqrt x) + 1 : ℕ) : ℤ) =
      ∑ d ∈ (primorial (Nat.sqrt x)).divisors,
        ArithmeticFunction.moebius d * ((x / d : ℕ) : ℤ) :=
  LegendreSieve.primeCounting_sub_add_one x hx

/-- **The polynomial coprimality theorem.** Over a finite field `K` with `q` elements, the number of
`m`-tuples of monic polynomials of degrees `n₁, …, n_m ≥ 1` with no non-unit common divisor is
`q^N − q^(N − m + 1)`, where `N = Σ nᵢ`.

* Archive: `PolynomialCoprimality.card_coprime_tuples`
  (`Formalizations.FieldTheory.Finite.PolynomialCoprimality`); the module cites no paper DOI of ours.
* Classical reference: S. Corteel, C. D. Savage, H. S. Wilf, D. Zeilberger, *A pentagonal number
  sieve*, J. Combin. Theory Ser. A 82 (1998); see also A. T. Benjamin, C. D. Bennett, *The probability
  of relatively prime polynomials*, Math. Mag. 80 (2007).
* Example: over `𝔽₂`, there are `2` coprime pairs of monic linear polynomials. -/
theorem card_coprime_tuples (K : Type*) [Field K] [Fintype K] (m : ℕ) (hm : 1 ≤ m) (n : Fin m → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    Nat.card {t : Fin m → Polynomial K // (∀ i, (t i).Monic ∧ (t i).natDegree = n i) ∧
        ∀ d : Polynomial K, (∀ i, d ∣ t i) → IsUnit d} =
      Fintype.card K ^ (∑ i, n i) - Fintype.card K ^ (∑ i, n i - m + 1) :=
  PolynomialCoprimality.card_coprime_tuples K m hm n hn

/-- **Lamé's theorem (1844).** Let `Lame.euclidSteps x y` be the number of division steps
`(a, b) ↦ (b, a mod b)` of Euclid's algorithm on `(x, y)` until the second entry is `0`. If `y > 0`
and the algorithm takes `n` steps, then `F_{n+1} ≤ y` (Fibonacci numbers, `F₁ = F₂ = 1`; equality at
consecutive Fibonacci numbers), and `n` is at most five times the number of decimal digits of `y`.

* Archive: `Lame.fib_euclidSteps_le` (`Formalizations.NumberTheory.Euclid.Lame`); the module cites no
  paper DOI of ours.
* Classical reference: G. Lamé, *Note sur la limite du nombre des divisions dans la recherche du plus
  grand commun diviseur entre deux nombres entiers*, C. R. Acad. Sci. Paris 19 (1844) 867–870.
* Example: `8` has one decimal digit, so Euclid's algorithm on `(x, 8)` takes at most `5` steps for
  every `x`; on `(13, 8)` it takes exactly `5` and `F₆ = 8`, so both bounds are attained. -/
theorem lame_fib_euclidSteps_le (x y : ℕ) (hy : 0 < y) :
    Nat.fib (Lame.euclidSteps x y + 1) ≤ y ∧ Lame.euclidSteps x y ≤ 5 * (Nat.digits 10 y).length :=
  Lame.fib_euclidSteps_le x y hy

/-- **Catalan numbers at primes.** For every prime `p`, `Catalan(p) ≡ 2 (mod p)`, from
`(p + 1) Catalan(p) = C(2p, p)` and `C(2p, p) ≡ 2 (mod p)` (Vandermonde and `p ∣ C(p, i)` for
`0 < i < p`).

* Archive: `PrimeCongruences.catalan_prime` (`Formalizations.Combinatorics.Enumerative.PrimeCongruences`);
  the module cites no paper DOI of ours.
* Classical reference: classical congruence; the archive module records that it was not found in
  Mathlib (28 October 2026).
* Example: `Catalan(5) = 42 ≡ 2 (mod 5)`. -/
theorem catalan_prime_zmod (p : ℕ) [Fact p.Prime] : (catalan p : ZMod p) = 2 :=
  PrimeCongruences.catalan_prime p

/-- **Derangements at primes.** For every prime `p`, the number of derangements of `p` objects
satisfies `D(p) ≡ −1 (mod p)` (Mathlib's `numDerangements`, from the recurrence
`D(n + 1) = (n + 1) D(n) + (−1)^(n + 1)`).

* Archive: `PrimeCongruences.numDerangements_prime`
  (`Formalizations.Combinatorics.Enumerative.PrimeCongruences`); the module cites no paper DOI of ours.
* Classical reference: classical congruence; the archive module records that it was not found in
  Mathlib (28 October 2026).
* Example: `D(5) = 44 ≡ −1 (mod 5)`. -/
theorem numDerangements_prime_zmod (p : ℕ) [Fact p.Prime] :
    ((numDerangements p : ℤ) : ZMod p) = -1 :=
  PrimeCongruences.numDerangements_prime p

/-- **Gaps of a numerical semigroup are at most `2g − 1`.** Let `⟨A⟩ ⊆ ℕ` be the additive submonoid
generated by `A` and suppose it has finitely many gaps (`P3a.gaps A`, the `x ∉ ⟨A⟩`), their number
being the genus `g = P3a.genus A`. Then every gap is at most `2g − 1`; in particular the Frobenius
number is at most `2g − 1`. Proof: `s ↦ g − s` injects the elements of `⟨A⟩` in `[0, g]` into the gaps
in `[0, g]`.

* Archive: `P3b.gap_le_two_mul_genus_sub_one`
  (`Formalizations.NumberTheory.NumericalSemigroup.GapBound`, on the definitions of
  `Formalizations.NumberTheory.NumericalSemigroup.GenusBound`).
* Paper: C. Marín, *The order generated by a column of the SU(n)_k S-matrix is locally a numerical
  semigroup ring (Part II)*, Zenodo (2026), doi:10.5281/zenodo.22864267, §6.
* Classical reference: classical (`F(S) + 1 ≤ 2 g(S)`, with equality exactly for symmetric
  numerical semigroups); see J. C. Rosales, P. A. García-Sánchez, *Numerical Semigroups*, Springer
  (2009).
* Example: if `7` is a gap then the genus is at least `4`; for `A = {3, 5}` (gaps `1, 2, 4, 7`) this
  is an equality. -/
theorem gap_le_two_mul_genus_sub_one (A : Set ℕ) (hfin : (P3a.gaps A).Finite) {g : ℕ}
    (hg : g ∉ AddSubmonoid.closure A) : g ≤ 2 * P3a.genus A - 1 :=
  P3b.gap_le_two_mul_genus_sub_one A hfin hg

end Formalizations.Reusable
