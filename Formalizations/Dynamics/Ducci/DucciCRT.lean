module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq

/-!
# A positive exponent satisfying local divisibility constraints while preserving a shift


## Results and constructions

* `DucciCRT.exists_exponent`
-/

@[expose] public section
namespace DucciCRT
theorem exists_exponent (m n b : ℕ) (hm : 0 < m) (hn : 0 < n) (L : ℕ → ℕ)
    (h : ∀ p ∈ m.primeFactors, L p ≠ 0 → p ∣ n → p ^ n.factorization p ∣ b) :
    ∃ E : ℕ, 0 < E ∧ (∀ p ∈ m.primeFactors, p ^ L p ∣ E) ∧ E * b ≡ b [MOD n] := by
  let A := ∏ p ∈ m.primeFactors, p ^ L p
  let N := n / n.gcd b
  have hd := Nat.gcd_dvd_left n b
  have hN : 0 < N := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.gcd_pos_of_pos_left b hn)
  have hA : 0 < A := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hc : A.Coprime N := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
    by_cases hL : L p = 0
    · simp [hL]
    have pp := ((Nat.mem_primeFactors_of_ne_zero hm.ne').mp hp).1
    apply Nat.Coprime.pow_left
    apply pp.coprime_iff_not_dvd.mpr
    intro hpN
    have hb := h p hp hL (hpN.trans (Nat.div_dvd_of_dvd hd))
    exact Nat.not_dvd_ordCompl pp hn.ne' (hpN.trans
      (Nat.div_dvd_div_left hd (Nat.dvd_gcd (Nat.ordProj_dvd n p) hb)))
  obtain ⟨x, hx, hx'⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨k, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hx
  refine ⟨A * (N + k), Nat.mul_pos hA (Nat.add_pos_left hN k), fun p hp =>
    Nat.dvd_mul_right_of_dvd (Finset.dvd_prod_of_mem (fun p => p ^ L p) hp) _, ?_⟩
  have he : A * (N + k) ≡ 1 [MOD N] := by
    rw [Nat.mul_add, Nat.mul_comm A N]
    exact Nat.ModEq.modulus_mul_add.trans hx'
  have hn' : n ∣ N * b := calc
    n = N * n.gcd b := (Nat.div_mul_cancel hd).symm
    _ ∣ N * b := Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right n b)
  simpa only [one_mul] using (he.mul_right' b).of_dvd hn'
end DucciCRT
