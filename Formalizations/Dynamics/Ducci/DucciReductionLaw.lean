module
public import Formalizations.Dynamics.Ducci.DucciRadical
public import Formalizations.Dynamics.Ducci.DucciRamified

/-!
# The reduction law for shifts when the prime divides the length

For `n = p ^ k * r` and a prime power modulus `p ^ l` with `l ≥ 1`, the group of realized shifts at
length `n` consists exactly of the multiples of `p ^ k` that come from length `r`.

The proof chains two results that are already here: `DucciRadical.realized`, which replaces the
modulus by its radical, and `DucciRamified.ramification`, which descends the pair of exponents
modulo `p`. The hypothesis `hx` says that the recurrent part does not vanish; without it the
statement fails, for instance at `n = 4` and `n = 8` with `p = 2`.

Breuer (Proposition 1 and Remark 3 of *Ducci sequences over abelian groups*, Comm. Algebra 27
(1999), 5999--6013) gives the inclusion from length `r` to length `n`. The period analogue
`P(p, n) = p ^ v * P(p, r)` is Proposition 5.9 of Dular, *Cycles of sums of integers*, Fibonacci
Quart. 58 (2020), 126--139, whose extension to `p ^ k` with `k ≥ 2` needs `p` non-Wieferich; the
statement below needs no such hypothesis.

## Results and constructions

* `DucciReductionLaw.rad_prime_pow`
* `DucciReductionLaw.reduction`
-/

@[expose] public section
noncomputable section
namespace DucciReductionLaw
open Papers.arxiv_2502_03345 DucciFitting DucciStride DucciRadPrep DucciRadical

/-- The radical of a prime power is the prime itself. -/
theorem rad_prime_pow {p l : ℕ} (hp : p.Prime) (hl : l ≠ 0) : rad (p ^ l) = p := by
  unfold rad
  rw [Nat.primeFactors_prime_pow hl hp, Finset.prod_singleton]

/-- Reduction law for `p ∣ n`: with `n = p ^ k * r`, a nonvanishing recurrent part (`hx`) and
`l ≥ 1`, a shift occurs at length `n` exactly when it is a multiple of `p ^ k` whose quotient
occurs at length `r`. -/
theorem reduction {p l k r n : ℕ} [Fact p.Prime] [NeZero r] (hl : 1 ≤ l)
    (hn : n = p ^ k * r) (hx : ∃ x : cycleSubgroup p n, x.val ≠ 0) (b : Fin n) :
    b ∈ B (p ^ l) n ↔
      p ^ k ∣ b.val ∧ ∃ b' : Fin r, b'.val = b.val / p ^ k ∧ b' ∈ B (p ^ l) r := by
  have hpp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos _
  have : NeZero n := ⟨by rw [hn]; exact Nat.mul_ne_zero hpp.ne' (NeZero.ne r)⟩
  have hrad := rad_prime_pow (Fact.out : p.Prime) (by omega : l ≠ 0)
  have e1 : ∀ (N : ℕ) [NeZero N] (c : Fin N), c ∈ B (p ^ l) N ↔ c ∈ B p N := by
    intro N _ c
    have h : ∀ (q q' : ℕ) [NeZero q] [NeZero q'], q = q' → B q N = B q' N := by
      intro q q' _ _ h; subst h; rfl
    rw [realized (m := p ^ l) (n := N), h _ _ hrad]
  rw [e1]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨hda, hdb, hr⟩ := (DucciRamified.ramification k hn hx a b.val).mp h
    have hlt : b.val / p ^ k < r := by
      rw [Nat.div_lt_iff_lt_mul hpp, mul_comm, ← hn]; exact b.isLt
    refine ⟨hdb, ⟨b.val / p ^ k, hlt⟩, rfl, ?_⟩
    rw [e1]
    exact ⟨a / p ^ k, Nat.div_pos (Nat.le_of_dvd ha hda) hpp, hr⟩
  · rintro ⟨hdb, b', hb', hm⟩
    rw [e1] at hm
    obtain ⟨a', ha', h⟩ := hm
    refine ⟨a' * p ^ k, Nat.mul_pos ha' hpp, ?_⟩
    rw [DucciRamified.ramification k hn hx]
    refine ⟨Dvd.intro_left _ rfl, hdb, ?_⟩
    rw [Nat.mul_div_cancel _ hpp, ← hb']
    exact h

end DucciReductionLaw
