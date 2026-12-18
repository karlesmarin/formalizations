/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciIVIndex
public import Formalizations.Dynamics.Ducci.DucciIIISize
public import Formalizations.Dynamics.Ducci.DucciFourier
public import Formalizations.Dynamics.Ducci.DucciVUltimo
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Formalizations.Dynamics.Ducci.DucciVGood

/-!
# Ducci V. Height restrictions on the indices of actual primes

For a prime p not dividing 90 this file derives the two maximum rules
and the restriction at lengths 6, 9 and 18 from the Fourier criterion,
the valuation theorem of Paper III and the distribution relations.
It proves necessity in the classification of Ducci V. It does not assert
that every admissible profile is realised or has positive density.

Technical record. Codex based on GPT-6, version not exposed, effort not exposed
by the interface, Prometeox main thread. The results and their scope are stated above.
-/

@[expose] public section

namespace DucciVHeight

noncomputable section

open DucciReversal DucciIVIndex DucciRadical DucciVGood DucciV
open scoped Classical

variable {p n ℓ : ℕ} [Fact p.Prime]

def s (p n : ℕ) [NeZero p] := orderOf (D p n ^ 2 * (H p n)⁻¹)

theorem pos (p n : ℕ) [NeZero p] : 0 < s p n := orderOf_pos _

theorem order_iff (p n b : ℕ) [NeZero p] :
    s p n ∣ b ↔ DucciStride.Rel p n (2*b) b := by
  rw [s, orderOf_dvd_iff_pow_eq_one, (commute.inv_right.pow_left 2).mul_pow, inv_pow,
    mul_inv_eq_one, DucciReturn.rel_iff, pow_mul]

/-- Every length prime to p admits a primitive root in this common overfield. -/
theorem root_exists (hp : p.Coprime n) :
    ∃ z : AlgebraicClosure (ZMod p), IsPrimitiveRoot z n := by
  have hn : NeZero (n : ZMod p) :=
    ⟨mt (ZMod.natCast_eq_zero_iff n p).mp ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hp)⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ n

theorem spectral {K : Type*} [Field K] (f : ZMod p →+* K)
    [NeZero n] {z : K} (hz : IsPrimitiveRoot z n) (hp : p.Coprime n) (b : ℕ) :
    s p n ∣ b ↔ Good K n b := by
  rw [order_iff, DucciFourier.rel f hz hp]
  unfold Good
  refine forall_congr' fun w => imp_congr_right fun hw => imp_congr_right fun _ => ?_
  have hw0 : w ≠ 0 := by
    intro he
    rw [he, zero_pow (NeZero.ne n)] at hw
    exact zero_ne_one hw
  have e : 2 + w + w⁻¹ = (1+w)^2 / w := by field_simp; ring
  rw [e, div_pow, div_eq_one_iff_eq (pow_ne_zero b hw0), pow_mul]

theorem common [NeZero n] (hp : p.Coprime 90) (hn : n ∣ 90) (b : ℕ) :
    s p n ∣ b ↔ Good (AlgebraicClosure (ZMod p)) n b := by
  have hc := hp.coprime_dvd_right hn
  obtain ⟨z, hz⟩ := root_exists hc
  exact spectral (algebraMap (ZMod p) _) hz hc b

/-- The odd part of the index is read from the order of the symmetric operator. -/
theorem valuation [NeZero n] (hn : 3 ≤ n) (hp : p.Coprime n)
    (hl : ℓ.Prime) (ho : ℓ ≠ 2) :
    padicValNat ℓ (I p n) = min (padicValNat ℓ n) (padicValNat ℓ (s p n)) := by
  have hd : (B p n).ncard ∣ n := by
    obtain ⟨e, he0, hen, he⟩ := exists_generator p n
    rw [ncard_B p n he0 hen he]
    exact Nat.div_dvd_of_dvd hen
  have hv : (B p n).ncard.factorization ℓ = n.factorization ℓ - (s p n).factorization ℓ :=
    DucciIIISize.valuation hn hp ho
  simp only [← Nat.factorization_def _ hl, I, Nat.factorization_div hd,
    Finsupp.tsub_apply, hv]
  omega

private theorem val_dvd {a b : ℕ} (hl : ℓ.Prime) (hb : b ≠ 0) (hd : a ∣ b) :
    padicValNat ℓ a ≤ padicValNat ℓ b := by
  rw [← Nat.factorization_def _ hl, ← Nat.factorization_def _ hl]
  exact ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hb hd) hb).mpr hd) ℓ

private theorem val_lcm {a b : ℕ} (hl : ℓ.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat ℓ (Nat.lcm a b) = max (padicValNat ℓ a) (padicValNat ℓ b) := by
  simp only [← Nat.factorization_def _ hl, Nat.factorization_lcm ha hb, Finsupp.sup_apply]

theorem height_mono {d : ℕ} [NeZero d] [NeZero n] (hl : ℓ.Prime) (hd : d ∣ n) :
    padicValNat ℓ (I p d) ≤ padicValNat ℓ (I p n) :=
  val_dvd hl (ne_zero_of_dvd_ne_zero (NeZero.ne n) (I_dvd p n)) (I_dvd_of_dvd p n hd)

/-- Exact, untruncated divisibilities of the return orders. -/
theorem order_bounds (hp : p.Coprime 90) :
    s p 18 ∣ Nat.lcm (s p 9) (s p 6) * 3 ∧
    (∀ t, s p 9 ∣ t → s p 18 ∣ t * 3 → s p 6 ∣ t) ∧
    s p 90 ∣ Nat.lcm (s p 30) (s p 45) * 3 ∧
    s p 90 ∣ Nat.lcm (s p 18) (Nat.lcm (s p 30) (s p 45)) := by
  obtain ⟨z, hz⟩ := root_exists (hp.coprime_dvd_right (by decide : 45 ∣ 90))
  have g6 := common hp (by decide : 6 ∣ 90)
  have g9 := common hp (by decide : 9 ∣ 90)
  have g18 := common hp (by decide : 18 ∣ 90)
  have g30 := common hp (by decide : 30 ∣ 90)
  have g45 := common hp (by decide : 45 ∣ 90)
  have g90 := common hp (by decide : 90 ∣ 90)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (g18 _).mpr ((step hz ((g9 _).mp (Nat.dvd_lcm_left _ _))).mpr
      ((g6 _).mp (Nat.dvd_lcm_right _ _)))
  · intro t h9 h18
    exact (g6 t).mpr ((step hz ((g9 t).mp h9)).mp ((g18 _).mp h18))
  · exact (g90 _).mpr (cover_five hz ((g30 _).mp (Nat.dvd_lcm_left _ _))
      ((g45 _).mp (Nat.dvd_lcm_right _ _)))
  · exact (g90 _).mpr (cover_three hz ((g18 _).mp (Nat.dvd_lcm_left _ _))
      ((g30 _).mp ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)))
      ((g45 _).mp ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))))

/-- If the order at length 18 has exactly one factor of 3 and length 9 has
none, removing the former leaves an annihilator at length 6. -/
theorem drop_three (hp : p.Coprime 90) (h9 : padicValNat 3 (s p 9) = 0)
    (h18 : padicValNat 3 (s p 18) = 1) : padicValNat 3 (s p 6) = 0 := by
  have hd : 3 ∣ s p 18 := by
    by_contra hn
    rw [padicValNat.eq_zero_of_not_dvd hn] at h18
    contradiction
  have he := Nat.div_mul_cancel hd
  have h0 : s p 18 / 3 ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact (pos p 18).ne he
  have hz : padicValNat 3 (s p 18 / 3) = 0 := by
    have e := congrArg (padicValNat 3) he
    rw [padicValNat.mul h0 (by decide), h18, show padicValNat 3 3 = 1 by decide +kernel] at e
    omega
  have hb : s p 18 ∣ Nat.lcm (s p 9) (s p 18 / 3) * 3 := by
    have hm := Nat.mul_dvd_mul_right (Nat.dvd_lcm_right (s p 9) (s p 18 / 3)) 3
    rw [he] at hm
    exact hm
  have ht := (order_bounds hp).2.1 _ (Nat.dvd_lcm_left _ _) hb
  have hu := val_dvd Nat.prime_three (Nat.lcm_ne_zero (pos p 9).ne' h0) ht
  rw [val_lcm Nat.prime_three (pos p 9).ne' h0, h9, hz] at hu
  omega

theorem jump (hp : p.Coprime 90)
    (hh : padicValNat 3 (I p 9) < padicValNat 3 (I p 18)) :
    padicValNat 3 (I p 6) < padicValNat 3 (I p 18) ∧
    padicValNat 3 (I p 18) ≤ 1 + max (padicValNat 3 (I p 6)) (padicValNat 3 (I p 9)) := by
  have h6 := valuation (by decide : 3 ≤ 6) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h9 := valuation (by decide : 3 ≤ 9) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h18 := valuation (by decide : 3 ≤ 18) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have hl := (Nat.lcm_pos (pos p 9) (pos p 6)).ne'
  have hu := val_dvd Nat.prime_three (mul_ne_zero hl (by decide : 3 ≠ 0)) (order_bounds hp).1
  rw [padicValNat.mul hl (by decide), val_lcm Nat.prime_three (pos p 9).ne' (pos p 6).ne',
    show padicValNat 3 3 = 1 by decide +kernel] at hu
  rw [show padicValNat 3 6 = 1 by decide +kernel] at h6
  rw [show padicValNat 3 9 = 2 by decide +kernel] at h9
  rw [show padicValNat 3 18 = 2 by decide +kernel] at h18
  by_cases e : padicValNat 3 (s p 18) = 1
  · have := drop_three hp (by omega) e
    omega
  · omega

theorem maximum_five (hp : p.Coprime 90) :
    padicValNat 5 (I p 90) = max (padicValNat 5 (I p 30)) (padicValNat 5 (I p 45)) := by
  have h5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨h5⟩
  have ma := height_mono (p := p) h5 (by decide : 30 ∣ 90)
  have mb := height_mono (p := p) h5 (by decide : 45 ∣ 90)
  have h30 := valuation (by decide : 3 ≤ 30) (hp.coprime_dvd_right (by decide)) h5 (by decide)
  have h45 := valuation (by decide : 3 ≤ 45) (hp.coprime_dvd_right (by decide)) h5 (by decide)
  have h90 := valuation (by decide : 3 ≤ 90) hp h5 (by decide)
  have hl := (Nat.lcm_pos (pos p 30) (pos p 45)).ne'
  have hu := val_dvd h5 (mul_ne_zero hl (by decide : 3 ≠ 0)) (order_bounds hp).2.2.1
  rw [padicValNat.mul hl (by decide), val_lcm h5 (pos p 30).ne' (pos p 45).ne',
    show padicValNat 5 3 = 0 by decide +kernel] at hu
  rw [show padicValNat 5 30 = 1 by decide +kernel] at h30
  rw [show padicValNat 5 45 = 1 by decide +kernel] at h45
  rw [show padicValNat 5 90 = 1 by decide +kernel] at h90
  omega

theorem maximum_three (hp : p.Coprime 90) (h0 : padicValNat 3 (I p 30) = 0) :
    padicValNat 3 (I p 90) = max (padicValNat 3 (I p 18)) (padicValNat 3 (I p 45)) := by
  have ma := height_mono (p := p) Nat.prime_three (by decide : 18 ∣ 90)
  have mb := height_mono (p := p) Nat.prime_three (by decide : 45 ∣ 90)
  have h18 := valuation (by decide : 3 ≤ 18) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h30 := valuation (by decide : 3 ≤ 30) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h45 := valuation (by decide : 3 ≤ 45) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
  have h90 := valuation (by decide : 3 ≤ 90) hp Nat.prime_three (by decide)
  have hl := (Nat.lcm_pos (pos p 30) (pos p 45)).ne'
  have hu := val_dvd Nat.prime_three (Nat.lcm_ne_zero (pos p 18).ne' hl) (order_bounds hp).2.2.2
  rw [val_lcm Nat.prime_three (pos p 18).ne' hl,
    val_lcm Nat.prime_three (pos p 30).ne' (pos p 45).ne'] at hu
  rw [show padicValNat 3 18 = 2 by decide +kernel] at h18
  rw [show padicValNat 3 30 = 1 by decide +kernel] at h30
  rw [show padicValNat 3 45 = 2 by decide +kernel] at h45
  rw [show padicValNat 3 90 = 2 by decide +kernel] at h90
  omega

/-- Proposition on the two maxima and a truncated height for every allowed prime. -/
theorem local_maxima (hp : p.Coprime 90) :
    (padicValNat 3 (I p 9) < padicValNat 3 (I p 18) →
      padicValNat 3 (I p 6) < padicValNat 3 (I p 18) ∧
      padicValNat 3 (I p 18) ≤ 1 + max (padicValNat 3 (I p 6)) (padicValNat 3 (I p 9))) ∧
    padicValNat 5 (I p 90) = max (padicValNat 5 (I p 30)) (padicValNat 5 (I p 45)) ∧
    (padicValNat 3 (I p 30) = 0 →
      padicValNat 3 (I p 90) = max (padicValNat 3 (I p 18)) (padicValNat 3 (I p 45))) :=
  ⟨jump hp, maximum_five hp, maximum_three hp⟩

private theorem length_pos (hn : n ∈ lengths) : NeZero n := by
  refine ⟨?_⟩
  intro he
  subst n
  exact (by decide : 0 ∉ lengths) hn

/-- Necessity in the main classification, with the original Ducci index. -/
theorem necessary (hp : p.Coprime 90) : Cond (fun n => I p n) := by
  refine ⟨?_, ?_, jump hp, ?_, maximum_five hp⟩
  · intro n hn
    have := length_pos hn
    exact I_dvd p n
  · intro d hd n hn hdn
    have := length_pos hn
    have := length_pos hd
    exact I_dvd_of_dvd p n hdn
  · intro hj
    change padicValNat 3 (I p 30) = 1
    have h30 := valuation (by decide : 3 ≤ 30) (hp.coprime_dvd_right (by decide)) Nat.prime_three (by decide)
    rw [show padicValNat 3 30 = 1 by decide +kernel] at h30
    have hn : padicValNat 3 (I p 30) ≠ 0 := fun h => (maximum_three hp h).symm.not_lt hj
    omega

def profile (p : ℕ) [NeZero p] := ofTuple (I p 3) (I p 5) (I p 6) (I p 9) (I p 10)
  (I p 15) (I p 18) (I p 30) (I p 45) (I p 90)

theorem profile_cond (hp : p.Coprime 90) : Cond (profile p) := by
  have hc := necessary hp
  have hs : ∀ n ∈ lengths, profile p n = I p n := by
    intro n hn
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨fun n hn => ?_, fun d hd n hn hdn => ?_, hc.2.2⟩
  · rw [hs n hn]
    exact hc.1 n hn
  · rw [hs d hd, hs n hn]
    exact hc.2.1 d hd n hn hdn

/-- Every actual ending has the form in the corollary of Paper V. -/
theorem actual_ending (hp : p.Coprime 90) : Ending (I p 18) (I p 30) (I p 45) (I p 90) :=
  (ultimo (I p 3) (I p 5) (I p 6) (I p 9) (I p 10) (I p 15) (I p 18) (I p 30) (I p 45)
    ⟨I p 90, profile_cond hp⟩ (I p 90)).mp (profile_cond hp)

theorem impossible : ¬ Cond (ofTuple 1 1 1 1 1 1 1 1 3 15) := by decide +kernel

theorem impossible_for_prime (hp : p.Coprime 90) :
    profile p ≠ ofTuple 1 1 1 1 1 1 1 1 3 15 := by
  intro h
  exact impossible (h ▸ profile_cond hp)

end

end DucciVHeight
