module
public import Formalizations.Dynamics.Ducci.DucciPrimeDensity
public import Mathlib.Data.Nat.Totient

/-!
# Bounding cyclotomic tails given the finite-level distributions


## Results and constructions

* `DucciTail.vanishes`
* `DucciTail.density`
-/

@[expose] public section
noncomputable section
namespace DucciTail
open Filter DucciPrimeDensity
open scoped Topology

def bound (n k : ℕ) : ℝ :=
  2 * n.totient * ∑ p ∈ n.primeFactors, 1 / ((p^k).totient : ℝ)

theorem vanishes (n : ℕ) : Tendsto (bound n) atTop (𝓝 0) := by
  have one (p : ℕ) (hp : p ∈ n.primeFactors) :
      Tendsto (fun k : ℕ => 1 / ((p^k).totient : ℝ)) atTop (𝓝 0) := by
    have h := Nat.prime_of_mem_primeFactors hp
    apply tendsto_const_nhds.div_atTop
    apply tendsto_natCast_atTop_atTop.comp
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt h.one_lt)
    intro k
    rw [Nat.totient_prime_pow_succ h]
    exact Nat.le_mul_of_pos_right _ (by have := h.one_lt; omega)
  have ht := tendsto_finsetSum (f := fun p k : ℕ => 1 / ((p^k).totient : ℝ))
    (a := fun _ => 0) n.primeFactors one
  unfold bound
  simpa only [Finset.sum_const_zero, mul_zero] using ht.const_mul (2 * (n.totient : ℝ))

theorem density (n : ℕ) (P : ℕ → Prop) (Q R : ℕ → ℕ → Prop) (δ ρ : ℕ → ℝ)
    (hq : ∀ k, Has (Q k) (δ k)) (hr : ∀ k, Has (R k) (ρ k))
    (hb : ∀ k, ρ k ≤ bound n (k+1))
    (hs : ∀ k p, Q k p → P p)
    (ho : ∀ k p, p.Prime → P p → ¬ Q k p → R k p) :
    ∃ L, Has P L ∧ ∀ k, 0 ≤ L - δ k ∧ L - δ k ≤ bound n (k+1) := by
  apply truncation P Q δ (fun k => bound n (k+1)) (fun k X => freq (R k) X - ρ k) hq
  · intro k
    simpa only [sub_self] using (show Tendsto (freq (R k)) atTop (𝓝 (ρ k)) from hr k).sub_const (ρ k)
  · exact (tendsto_add_atTop_iff_nat 1).mpr (vanishes n)
  intro k
  apply Eventually.of_forall
  intro X
  have aux (t : ℕ) : count (Q k) t ≤ count P t ∧ count P t ≤ count (Q k) t + count (R k) t := by
    induction t with
    | zero => simp [count]
    | succ t ih =>
      have h := hs k t
      have g := ho k t
      unfold count at *
      simp only [Nat.count_succ]
      split_ifs <;> first | omega | tauto
  obtain ⟨hl,hu⟩ := aux (X+1)
  have hlo : freq (Q k) X ≤ freq P X := div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  have hhi : freq P X ≤ freq (Q k) X + freq (R k) X := by
    rw [freq, freq, freq, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)
  exact ⟨sub_nonneg.mpr hlo, by linarith [hb k]⟩
end DucciTail
