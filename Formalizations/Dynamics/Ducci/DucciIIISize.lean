module
public import Formalizations.Dynamics.Ducci.DucciFullOrder
public import Formalizations.Dynamics.Ducci.DucciPrimeOrder
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Shift counts and odd valuations for lengths coprime to the prime


## Results and constructions

* `DucciIIISize.odd`
* `DucciIIISize.even`
* `DucciIIISize.valuation`
-/

@[expose] public section
namespace DucciIIISize
open DucciReversal DucciRadical
open scoped Classical

variable {p n : ℕ} [Fact p.Prime]

theorem odd (hn : 3 ≤ n) (hp : Nat.Coprime p n) (ho : Odd n) :
    let w := orderOf (D p n ^ 2 * (H p n)⁻¹)
    (B p n).ncard = n / Nat.gcd n w := by
  have : NeZero n := ⟨by omega⟩
  have hh := DucciPrimeOrder.full_coprime hn hp
  have hf := DucciReturn.odd p n (by rw [hh]; exact ho)
  rw [hh] at hf
  have hq : Nat.Coprime ((n+1)/2) n := by
    refine (show Nat.Coprime (n+1) n by simp).of_dvd_left ?_
    obtain ⟨j, hj⟩ := ho
    exact ⟨2, by omega⟩
  have hg := ho.coprime_two_left.of_dvd_left (Nat.gcd_dvd_right (orderOf (D p n)) 2)
  dsimp only
  rw [DucciFullOrder.card hf hh, Nat.gcd_comm n, hq.gcd_mul_left_cancel,
    hg.gcd_mul_right_cancel, Nat.gcd_comm]

theorem even (hn : 3 ≤ n) (hp : Nat.Coprime p n) (he : Even n) :
    let W := D p n ^ 2 * (H p n)⁻¹
    let w := orderOf W
    (B p n).ncard = n / Nat.gcd n
      (if Even w ∧ W ^ (w/2) = H p n ^ (n/2) then (w+n)/2 else w) := by
  have : NeZero n := ⟨by omega⟩
  have hh := DucciPrimeOrder.full_coprime hn hp
  have hf := DucciReturn.even p n (by rw [hh]; exact he)
  rw [hh] at hf
  exact DucciFullOrder.card hf hh

private theorem quotient {w : ℕ} (hn : n ≠ 0) (hw : w ≠ 0) (ℓ : ℕ) :
    (n / Nat.gcd n w).factorization ℓ = n.factorization ℓ - w.factorization ℓ := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left n w), Nat.factorization_gcd hn hw,
    Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

theorem valuation (hn : 3 ≤ n) (hp : Nat.Coprime p n) {ℓ : ℕ} (hℓ : ℓ ≠ 2) :
    let w := orderOf (D p n ^ 2 * (H p n)⁻¹)
    (B p n).ncard.factorization ℓ = n.factorization ℓ - w.factorization ℓ := by
  intro w
  have hw : w ≠ 0 := (orderOf_pos _).ne'
  have hn0 : n ≠ 0 := by omega
  rw [← quotient hn0 hw ℓ]
  rcases Nat.even_or_odd n with he | ho
  · rw [even hn hp he]
    split_ifs with h
    · have hd : (w+n)/2*2 = w+n :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (h.1.add he))
      have hb : (w+n)/2 ≠ 0 := by omega
      have hg : Nat.gcd n w = Nat.gcd n ((w+n)/2*2) := by
        rw [hd, Nat.gcd_add_self_right]
      change (n / Nat.gcd n ((w+n)/2)).factorization ℓ = _
      rw [hg, quotient hn0 hb, quotient hn0 (mul_ne_zero hb (by decide : 2 ≠ 0)),
        Nat.factorization_mul hb (by decide : 2 ≠ 0), Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_eq_of_ne hℓ, Nat.add_zero]
    · rfl
  · rw [odd hn hp ho]

end DucciIIISize
