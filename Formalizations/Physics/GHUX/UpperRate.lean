/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.UpperSmall

/-!
# T7. Arithmetic of the uniform estimates

Products and sums preserve the order in ε. Extracting a factor with a denominator of minimal size
c εʲ costs at most j powers. The case of positive roots separated from zero is included.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion.Upper
open GHUX.Spectral GHUX.Spectral.Parameters
noncomputable section

variable {x y z : Obs} {k j : ℕ}

namespace Rate

theorem const (k : ℕ) (a : ℝ) : Rate k (fun _ => a) := by
  refine ⟨Bd.const a,1,by norm_num,fun _ _ _ hp => ?_⟩
  simpa only [sub_self,abs_zero,one_mul] using hp.cost_nonneg k

theorem congr (hx : Rate k x) (h : ∀ p : Parameters, Good p → x p = y p) : Rate k y := by
  obtain ⟨A,hA,hX⟩ := hx.bd
  refine ⟨⟨A,hA,fun p hp => ?_⟩,hx.diff.congr (fun p q hp hq => ?_)⟩
  · rw [← h p hp]; exact hX p hp
  · rw [h p hp,h q hq]

theorem up (hx : Rate k x) (h : k ≤ j) : Rate j x := by
  obtain ⟨A,hA,hX⟩ := hx.diff
  refine ⟨hx.bd,A,hA,fun e p q hp => (hX e p q hp).trans ?_⟩
  unfold cost
  have he := hp.ep
  have ho : 1 ≤ e⁻¹ := (one_le_inv₀ he).mpr hp.eu
  gcongr

theorem add (hx : Rate k x) (hy : Rate k y) :
    Rate k (fun p => x p + y p) :=
  ⟨hx.bd.add hy.bd,(hx.diff.add hy.diff).congr (by intros; ring)⟩

theorem sub (hx : Rate k x) (hy : Rate k y) :
    Rate k (fun p => x p - y p) :=
  ⟨hx.bd.sub hy.bd,(hx.diff.sub hy.diff).congr (by intros; ring)⟩

theorem neg (hx : Rate k x) : Rate k (fun p => -x p) :=
  ((Rate.const k 0).sub hx).congr (by intros; ring)

theorem mul (hx : Rate k x) (hy : Rate k y) :
    Rate k (fun p => x p * y p) :=
  ⟨hx.bd.mul hy.bd,((hx.diff.left hy.bd).add (hy.diff.right hx.bd)).congr (by intros; ring)⟩

theorem pow (hx : Rate k x) (n : ℕ) : Rate k (fun p => x p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Rate.const k 1
  | succ n ih => simpa only [pow_succ] using ih.mul hx

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Obs)
    (h : ∀ i ∈ s, Rate k (f i)) : Rate k (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rate.const k 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Loss of j powers, without requiring the quotient to be defined at s = 0. -/
theorem extract (hx : Rate k x) (hy : Rate k y) (hz : Bd z)
    (heq : ∀ p, Good p → x p = y p * z p) {c : ℝ} (hc : 0 < c)
    (hden : ∀ e p q, Pair e p q → c * e^j ≤ |y p|) : Rate (k+j) z := by
  refine ⟨hz,(hx.diff.sub (hy.diff.right hz)).loss hc ?_⟩
  intro e p q hp
  refine (mul_le_mul_of_nonneg_right (hden e p q hp) (abs_nonneg _)).trans_eq ?_
  rw [← abs_mul,heq p hp.left,heq q hp.right]
  congr 1
  ring

theorem recover (hx : Rate k x) (hy : Rate k y) (hz : Bd z)
    (heq : ∀ p, Good p → x p = y p * z p) {c : ℝ} (hc : 0 < c)
    (hden : ∀ p, Good p → c ≤ y p) : Rate k z := by
  refine hx.extract (j := 0) hy hz heq hc (fun e p q hp => ?_)
  rw [pow_zero,mul_one]
  exact (hden p hp.left).trans (le_abs_self _)

theorem root (hx : Rate k (fun p => x p ^ 2)) (hb : Bd x)
    {c : ℝ} (hc : 0 < c) (hden : ∀ p, Good p → c ≤ x p) : Rate k x := by
  refine ⟨hb,hx.diff.loss (j := 0) hc ?_⟩
  intro e p q hp
  have h : c ≤ |x p + x q| :=
    (le_add_of_le_of_nonneg (hden p hp.left) (hc.le.trans (hden q hp.right))).trans (le_abs_self _)
  rw [pow_zero,mul_one]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq ?_
  rw [← abs_mul]
  congr 1
  ring

end Rate

end
end GHUX.Condicion.Upper
