module
public import Formalizations.Dynamics.Ducci.DucciIIISize
public import Formalizations.Dynamics.Ducci.DucciIIIEight

/-!
# The two-adic valuation of the shift count for even lengths coprime to the prime


## Results and constructions

* `DucciIIIDyadic.equal_sum`
* `DucciIIIDyadic.unequal_sum`
* `DucciIIIDyadic.special`
* `DucciIIIDyadic.ordinary`
* `DucciIIIDyadic.valuation`
-/

@[expose] public section
noncomputable section
namespace DucciIIIDyadic
open DucciReversal DucciRadical
open scoped Classical

private theorem lower_sum {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hlt : m.factorization 2 < n.factorization 2) :
    (m+n).factorization 2 = m.factorization 2 := by
  let k := m.factorization 2
  have hd : 2^(k+1) ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hlt
  have hsum : m+n ≠ 0 := by omega
  apply le_antisymm
  · by_contra! h
    have hu : 2^(k+1) ∣ m+n := (Nat.prime_two.pow_dvd_iff_le_factorization hsum).mpr h
    have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp
      ((Nat.dvd_add_iff_left hd).mpr hu)
    exact (Nat.not_succ_le_self k) hh
  · apply (Nat.prime_two.pow_dvd_iff_le_factorization hsum).mp
    exact Nat.dvd_add ((Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr le_rfl)
      ((pow_dvd_pow 2 k.le_succ).trans hd)

private theorem odd_part {m k : ℕ} (hm : m ≠ 0) (hk : m.factorization 2 = k) :
    ∃ r, m = 2^k*r ∧ Odd r := by
  obtain ⟨r,hr⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr hk.ge
  refine ⟨r,hr,?_⟩
  rcases Nat.even_or_odd r with he | ho
  · have hd : 2^(k+1) ∣ m := by
      rw [hr, pow_succ]
      exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp he)
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp hd
    omega
  exact ho

theorem equal_sum {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (he : m.factorization 2 = n.factorization 2) :
    m.factorization 2 < (m+n).factorization 2 := by
  obtain ⟨r,hr,hro⟩ := odd_part hm (rfl : m.factorization 2 = _)
  obtain ⟨s,hs,hso⟩ := odd_part hn he.symm
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : m+n ≠ 0)).mp
  calc
    _ ∣ 2^m.factorization 2 * (r+s) := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp (hro.add_odd hso))
    _ = m+n := by rw [Nat.mul_add, ← hr, ← hs]

theorem unequal_sum {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (he : m.factorization 2 ≠ n.factorization 2) :
    (m+n).factorization 2 = min (m.factorization 2) (n.factorization 2) := by
  rcases lt_or_gt_of_ne he with h | h
  · rw [min_eq_left h.le, lower_sum hm hn h]
  · rw [min_eq_right h.le, Nat.add_comm, lower_sum hn hm h]

theorem special {n w : ℕ} (hn : n ≠ 0) (hw : w ≠ 0) (he : Even n) (he' : Even w) :
    (n / Nat.gcd n ((w+n)/2)).factorization 2 =
      if w.factorization 2 = n.factorization 2 then 0
      else n.factorization 2 - min (n.factorization 2) (w.factorization 2) + 1 := by
  have hn' := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp (even_iff_two_dvd.mp he)
  have hw' := (Nat.prime_two.dvd_iff_one_le_factorization hw).mp (even_iff_two_dvd.mp he')
  have hd := even_iff_two_dvd.mp (he'.add he)
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd hn (by omega : (w+n)/2 ≠ 0), Finsupp.inf_apply,
    Nat.factorization_div hd, Finsupp.tsub_apply, Nat.prime_two.factorization_self]
  split_ifs with h
  · have := equal_sum hw hn h
    omega
  · rw [unequal_sum hw hn h]
    omega

theorem ordinary {n w : ℕ} (hn : n ≠ 0) (hw : w ≠ 0) :
    (n / Nat.gcd n w).factorization 2 = n.factorization 2 - w.factorization 2 := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd hn hw, Finsupp.inf_apply]
  omega

variable {p n : ℕ} [Fact p.Prime]

theorem valuation (hn : 3 ≤ n) (hp : Nat.Coprime p n) (he : Even n) :
    let W := D p n ^ 2 * (H p n)⁻¹
    let w := orderOf W
    let t := w.factorization 2
    let a := n.factorization 2
    (B p n).ncard.factorization 2 =
      if Even w ∧ W ^ (w/2) = H p n ^ (n/2) then
        if t = a then 0 else a - min a t + 1
      else a-t := by
  intro W w t a
  have hw : w ≠ 0 := (orderOf_pos _).ne'
  rw [DucciIIISize.even hn hp he]
  change (n / Nat.gcd n
    (if Even w ∧ W ^ (w/2) = H p n ^ (n/2) then (w+n)/2 else w)).factorization 2 = _
  by_cases h : Even w ∧ W ^ (w/2) = H p n ^ (n/2)
  · rw [ite_eq_left h, ite_eq_left h]
    exact special (by omega) hw he h.1
  · rw [ite_eq_right h, ite_eq_right h]
    exact ordinary (by omega) hw

end DucciIIIDyadic
