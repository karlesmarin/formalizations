/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Ducci IV: the local rule at the last level, computed

The computable definitions of the section on the rule at the last level: the size `g(b)` of the
subgroup `⟨-1, 2⟩` of `(ℤ/b)^×`, `c(b) = φ(b)/g(b)`, the prime sets `Pow` and `Pow₀`, the integers
`R` and `T`, the exponent `h_ℓ(d)` read from the local rule (defined by the rule, as the paper uses
it before defining it), and `M(n)`. The checks of the paper are decided by kernel evaluation,
without `native_decide`: `R = T = 0` at `d = 45` (so `M(90) = 2`), `R = 0`, `T = 1`,
`g(231)/g(33) = 60/10` at `d = 231` and `ℓ = 3`, `M(462) = 42`, and the eight rows of the table of
possible sizes. That the rule gives the maximum of `v_ℓ(I_n)` under `𝓕_n` is the main theorem of the
paper and is not formalized here.

## Main results

* `DucciIVLocal.g`: the size of `⟨-1, 2⟩` in the units modulo `b`
* `DucciIVLocal.c`: `c(b) = φ(b)/g(b)`
* `DucciIVLocal.R`: the integer `R`
* `DucciIVLocal.T`: the integer `T`
* `DucciIVLocal.h`: the exponent `h_ℓ(d)` given by the local rule
* `DucciIVLocal.M`: the integer `M(n)`
* `DucciIVLocal.vl_eq`: the counting valuation is `padicValNat`
* `DucciIVLocal.c_45`: `c(b) = 1` for all `b ∣ 45`
* `DucciIVLocal.check_45_three`: `R = T = 0` at `d = 45`, `ℓ = 3`
* `DucciIVLocal.check_45_five`: `R = T = 0` at `d = 45`, `ℓ = 5`
* `DucciIVLocal.M_90`: `M(90) = 2`
* `DucciIVLocal.check_231`: the values at `d = 231`, `ℓ = 3`
* `DucciIVLocal.M_462`: `M(462) = 42`
* `DucciIVLocal.soporte`: the eight values `M(n)` of the table of sizes

## References

* C. Marín, *The shifts that survive. From closure at the divisors to Ducci's problem at full length*, preprint (2026), no DOI yet; Section "The rule at the last level" and the table of sizes under `𝓕_n`.
-/

@[expose] public section

namespace DucciIVLocal

/-- `ℓ`-adic valuation, by counting the powers of `ℓ` dividing `x` (so that it evaluates in the
kernel); equal to `padicValNat ℓ x` for `ℓ` prime and `x > 0` (`vl_eq`). -/
def vl (ℓ x : ℕ) : ℕ := ((Finset.range (x + 1)).filter (fun e => ℓ ^ e ∣ x)).card - 1

/-- The prime divisors of `d`, as the divisors with exactly two divisors. -/
def pf (d : ℕ) : Finset ℕ := (Nat.divisors d).filter (fun t => (Nat.divisors t).card = 2)

/-- `g(b) = |⟨-1, 2⟩|` in `(ℤ/b)^×` for odd `b`, counted as the number of residues
`±2^k mod b`. -/
def g (b : ℕ) : ℕ := ((Finset.range b).biUnion (fun k => {2 ^ k % b, (b - 2 ^ k % b) % b})).card

/-- `c(b) = φ(b) / g(b)`. -/
def c (b : ℕ) : ℕ := Nat.totient b / g b

/-- The set `Pow = {t ∣ d : ℓ ∣ d / t}` of primes. -/
def Pow (ℓ d : ℕ) : Finset ℕ := (pf d).filter (fun t => ℓ ∣ d / t)

/-- `k_t = t` if `t² ∣ d`, and `t - 1` otherwise. -/
def k (d t : ℕ) : ℕ := if t ^ 2 ∣ d then t else t - 1

/-- The set `Pow₀ = {t ∈ Pow : ℓ ∤ k_t}`. -/
def Pow0 (ℓ d : ℕ) : Finset ℕ := (Pow ℓ d).filter (fun t => ¬ ℓ ∣ k d t)

/-- `d_J = d / ∏_{t ∈ J} t`. -/
def dJ (d : ℕ) (J : Finset ℕ) : ℕ := d / ∏ t ∈ J, t

/-- `R = Σ_{J ⊆ Pow} (-1)^{|J|} c(d_J)`. -/
def R (ℓ d : ℕ) : ℤ :=
  ∑ J ∈ (Pow ℓ d).powerset, (-1) ^ J.card * (c (dJ d J) : ℤ)

/-- `T = Σ_{J ⊆ Pow₀} (-1)^{|J|} c(d_J)_{ℓ'}`, where `x_{ℓ'} = x / ℓ^{v_ℓ(x)}`. -/
def T (ℓ d : ℕ) : ℤ :=
  ∑ J ∈ (Pow0 ℓ d).powerset, (-1) ^ J.card * ((c (dJ d J) / ℓ ^ vl ℓ (c (dJ d J)) : ℕ) : ℤ)

/-- The number `b = v_ℓ(k_t)` of the unique `t ∈ Pow` with `b > 0` and
`v_ℓ(g(d) / g(d/t)) = b` (and `0` if there is none; the uniqueness of such `t` is not formalized). -/
def bt (ℓ d : ℕ) : ℕ :=
  ((Pow ℓ d).filter (fun t => 0 < vl ℓ (k d t) ∧ vl ℓ (g d / g (d / t)) = vl ℓ (k d t))).sup
    (fun t => vl ℓ (k d t))

/-- The exponent `h_ℓ(d)` of the local rule: `1` if `d` is prime or a product of two distinct
primes; otherwise `a = v_ℓ(d)` if `R > 0`, `0` if `T = 0`, and `min(a, b)` in the remaining case
`R = 0 < T`. -/
def h (ℓ d : ℕ) : ℕ :=
  if (Nat.divisors d).card = 2 ∨ ((Nat.divisors d).card = 4 ∧ (pf d).card = 2) then 1
  else if 0 < R ℓ d then vl ℓ d
  else if T ℓ d = 0 then 0
  else min (vl ℓ d) (bt ℓ d)

/-- `M(n)`: `n` if `n` is odd or `4 ∣ n`; `2 ∏_{ℓ ∣ d} ℓ^{h_ℓ(d)}` for `n = 2d`, `d` odd. -/
def M (n : ℕ) : ℕ :=
  if n % 2 = 1 ∨ 4 ∣ n then n else 2 * ∏ ℓ ∈ pf (n / 2), ℓ ^ h ℓ (n / 2)

theorem check_45_three : R 3 45 = 0 ∧ T 3 45 = 0 := by decide +kernel
theorem check_45_five : R 5 45 = 0 ∧ T 5 45 = 0 := by decide +kernel

/-- At `d = 45` the groups `⟨-1, 2⟩` exhaust the units for all `b ∣ 45`, so `c(b) = 1`. -/
theorem c_45 : ∀ b ∈ Nat.divisors 45, c b = 1 := by decide +kernel

theorem Pow_45 : Pow 3 45 = {3, 5} ∧ Pow0 3 45 = {5} ∧ Pow 5 45 = {3} ∧ Pow0 5 45 = {3} := by
  decide +kernel

theorem M_90 : M 90 = 2 := by decide +kernel

/-- The values at `d = 231 = 3·7·11` and `ℓ = 3`. -/
theorem check_231 : R 3 231 = 0 ∧ T 3 231 = 1 ∧ g 231 = 60 ∧ g 33 = 10 ∧
    c 231 = 2 ∧ c 33 = 2 ∧ c 21 = 1 ∧ c 3 = 1 := by decide +kernel

theorem M_462 : M 462 = 42 := by decide +kernel

theorem M_18 : M 18 = 6 := by decide +kernel
theorem M_30 : M 30 = 30 := by decide +kernel
theorem M_45 : M 45 = 45 := by decide +kernel
theorem M_126 : M 126 = 126 := by decide +kernel
theorem M_198 : M 198 = 6 := by decide +kernel
theorem M_330 : M 330 = 10 := by decide +kernel

/-- The eight rows of the table of sizes under `𝓕_n`: the value `M(n)`. -/
theorem soporte : M 18 = 6 ∧ M 30 = 30 ∧ M 45 = 45 ∧ M 90 = 2 ∧ M 126 = 126 ∧ M 198 = 6 ∧
    M 330 = 10 ∧ M 462 = 42 :=
  ⟨M_18, M_30, M_45, M_90, M_126, M_198, M_330, M_462⟩

/-- The minima of the table, `n / M(n)`. -/
theorem soporte_min : 18 / M 18 = 3 ∧ 30 / M 30 = 1 ∧ 45 / M 45 = 1 ∧ 90 / M 90 = 45 ∧
    126 / M 126 = 1 ∧ 198 / M 198 = 33 ∧ 330 / M 330 = 33 ∧ 462 / M 462 = 11 := by
  rw [M_18, M_30, M_45, M_90, M_126, M_198, M_330, M_462]
  decide

/-- The number of cases (distinct sizes) of the table: the number of divisors of `M(n)`. -/
theorem soporte_casos : (Nat.divisors (M 18)).card = 4 ∧ (Nat.divisors (M 30)).card = 8 ∧
    (Nat.divisors (M 45)).card = 6 ∧ (Nat.divisors (M 90)).card = 2 ∧
    (Nat.divisors (M 126)).card = 12 ∧ (Nat.divisors (M 198)).card = 4 ∧
    (Nat.divisors (M 330)).card = 4 ∧ (Nat.divisors (M 462)).card = 8 := by
  rw [M_18, M_30, M_45, M_90, M_126, M_198, M_330, M_462]
  decide +kernel

/-- The possible sizes of `B(n, p)` at `n = 462`: `n` divided by the divisors of `M(462)`. -/
theorem sizes_462 : (Nat.divisors (M 462)).image (fun e => 462 / e) =
    {11, 22, 33, 66, 77, 154, 231, 462} := by
  rw [M_462]
  decide +kernel

theorem vl_eq (ℓ x : ℕ) (hℓ : ℓ.Prime) (hx : 0 < x) : vl ℓ x = padicValNat ℓ x := by
  have hset : (Finset.range (x + 1)).filter (fun e => ℓ ^ e ∣ x) =
      Finset.range (padicValNat ℓ x + 1) := by
    ext e
    have := Fact.mk hℓ
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [padicValNat_dvd_iff_le hx.ne']
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h
      have hd : ℓ ^ e ∣ x := (padicValNat_dvd_iff_le hx.ne').mpr (by omega)
      have h1 : ℓ ^ e ≤ x := Nat.le_of_dvd hx hd
      have h2 : e < ℓ ^ e := Nat.lt_pow_self hℓ.one_lt
      exact ⟨by omega, by omega⟩
  rw [vl, hset, Finset.card_range]
  simp

end DucciIVLocal
