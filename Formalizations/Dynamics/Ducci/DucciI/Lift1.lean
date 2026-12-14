/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Ret

/-!
# Ducci I: lifting a relation from level p^l to p^(l+1)

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. A
relation `D^α = H^β` on `K(ℤ_{p^l}^n)` is encoded by the operator `x ↦ H^(-β) D^α x`; the tuple form
of the lifting lemma follows, together with the lifting of `H^j = I` for `p ∤ n` and the comparison
of the first returns at levels `p` and `p^2` for `p ∤ 2n`.

## Main results

* `DucciI.rel_lift`: tuple form of the lifting lemma: a relation on `K(ℤ_{p^l}^n)` gives `D^(pα) = H^(pβ)` on `K(ℤ_{p^(l+1)}^n)`
* `DucciI.shift_lift`: for `p ∤ n`, `H^j = I` on `K` modulo `p^l` lifts to `p^(l+1)`
* `DucciI.lift_levels`: for `p ∤ 2n`: the first returns at levels `p` and `p^2` satisfy `a₂ ∈ {a₁, p a₁}`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345
open scoped ArithmeticFunction.Omega

namespace DucciI

section Transport

variable {n : ℕ}

theorem rel_of_eq {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') {α : ℕ} {β : ℤ}
    (h : Rel m n α β) : Rel m' n α β := by
  subst e; exact h

theorem maxPer_of_eq {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') :
    maxPer m n = maxPer m' n := by
  subst e; rfl

theorem retSet_of_eq {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') :
    retSet m n = retSet m' n := by
  subst e; rfl

end Transport

section ZModKer

/-- Kernel of the reduction `ℤ_b → ℤ_a` (`a ∣ b`): the multiples of `a`. -/
theorem zmod_cast_eq_zero {a b : ℕ} [NeZero b] (hd : a ∣ b) (x : ZMod b)
    (h : ZMod.castHom hd (ZMod a) x = 0) : ∃ y : ZMod b, x = (a : ZMod b) * y := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨(c : ZMod b), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul]

theorem castTuple_eq_zero {a b n : ℕ} [NeZero b] (hd : a ∣ b) (x : Fin n → ZMod b)
    (h : castTuple hd x = 0) : ∃ w : Fin n → ZMod b, x = (a : ZMod b) • w := by
  have : ∀ i, ∃ y : ZMod b, x i = (a : ZMod b) * y := fun i =>
    zmod_cast_eq_zero hd (x i) (by
      have := congrFun h i
      simpa only [castTuple_apply, Pi.zero_apply] using this)
  choose w hw using this
  exact ⟨w, funext fun i => by rw [hw i]; rfl⟩

end ZModKer

section Zop

variable {n : ℕ}

/-- The operator `x ↦ H^(-β) D^α x` on `ℤ_L^n`. -/
def zop (L α : ℕ) (β : ℤ) : Module.End (ZMod L) (Fin n → ZMod L) where
  toFun x := shiftZPow (-β) ((map^[α]) x)
  map_add' x y := by
    simp only [map_iterate_add, shiftZPow_add_vec]
  map_smul' c x := by
    simp only [map_iterate_smul, shiftZPow_smul, RingHom.id_apply]

theorem zop_apply (L α : ℕ) (β : ℤ) (x : Fin n → ZMod L) :
    zop L α β x = shiftZPow (-β) ((map^[α]) x) := rfl

theorem zop_pow_apply (L α : ℕ) (β : ℤ) (k : ℕ) (x : Fin n → ZMod L) :
    (zop L α β ^ k) x = shiftZPow (-((k : ℤ) * β)) ((map^[k * α]) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, zop_apply, map_iterate_shiftZPow,
      ← Function.iterate_add_apply, ← shiftZPow_add]
    have h1 : α + k * α = (k + 1) * α := by ring
    have h2 : -β + -((k : ℤ) * β) = -(((k + 1 : ℕ) : ℤ) * β) := by push_cast; ring
    rw [h1, h2]

theorem zop_map_iterate (L α : ℕ) (β : ℤ) (N : ℕ) (x : Fin n → ZMod L) :
    zop L α β ((map^[N]) x) = (map^[N]) (zop L α β x) := by
  rw [zop_apply, zop_apply, map_iterate_shiftZPow, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, add_comm]

theorem rel_iff_zop {L : ℕ} [NeZero L] (α : ℕ) (β : ℤ) :
    Rel L n α β ↔ ∀ v ∈ cycleSubgroup L n, zop L α β v = v := by
  constructor
  · intro h v hv
    rw [zop_apply, h v hv, shiftZPow_neg_cancel]
  · intro h v hv
    have := congrArg (shiftZPow β) (h v hv)
    rwa [zop_apply, shiftZPow_cancel_neg] at this

end Zop

section Lift

variable {n : ℕ}

/-- Tuple form of `lem:lift`: a relation `D^α = H^β` on `K(ℤ_{p^l}^n)` (`l ≥ 1`) gives
`D^(pα) = H^(pβ)` on `K(ℤ_{p^(l+1)}^n)`. -/
theorem rel_lift {p l : ℕ} [NeZero p] (hl : 1 ≤ l) {α : ℕ} {β : ℤ} (h : Rel (p ^ l) n α β) :
    Rel (p ^ (l + 1)) n (p * α) (p * β) := by
  have hd : p ^ l ∣ p ^ (l + 1) := pow_dvd_pow p (Nat.le_succ l)
  -- `Z ≡ 1 (mod p^l)` on `K`
  have hstep1 : ∀ u ∈ cycleSubgroup (p ^ (l + 1)) n, ∃ w,
      zop (p ^ (l + 1)) α β u - u = ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) • w := by
    intro u hu
    apply castTuple_eq_zero hd
    rw [_root_.map_sub, zop_apply, ← shiftZPow_castTuple, ← map_iterate_castTuple,
      h _ (cast_cycle' hd u hu), shiftZPow_neg_cancel, sub_self]
  have hstep3 : ∀ v ∈ cycleSubgroup (p ^ (l + 1)) n, ∃ w ∈ cycleSubgroup (p ^ (l + 1)) n,
      zop (p ^ (l + 1)) α β v - v = ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) • w := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := exists_preimage hv (n * Ω (p ^ (l + 1)))
    obtain ⟨w, hw⟩ := hstep1 u hu
    refine ⟨(map^[n * Ω (p ^ (l + 1))]) w, ?_, ?_⟩
    · have : (map^[n * Ω (p ^ (l + 1))]) w ∈ {x | ∃ y, (map^[n * Ω (p ^ (l + 1))]) y = x} :=
        ⟨w, rfl⟩
      rw [lem_stable (p ^ (l + 1)) n _ le_rfl] at this
      exact this
    · rw [zop_map_iterate, ← map_iterate_sub, hw, map_iterate_smul]
  have hqq : ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) * ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
    exact pow_dvd_pow p (by omega)
  have hpq : (p : ZMod (p ^ (l + 1))) * ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_succ']
  rw [rel_iff_zop]
  intro v hv
  obtain ⟨w, hwK, hw⟩ := hstep3 v hv
  obtain ⟨w', -, hw'⟩ := hstep3 w hwK
  have hZv : zop (p ^ (l + 1)) α β v = v + ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) • w := by
    rw [← hw]; abel
  have hZw : zop (p ^ (l + 1)) α β w = w + ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) • w' := by
    rw [← hw']; abel
  have key : ∀ k : ℕ, (zop (p ^ (l + 1)) α β ^ k) v =
      v + (k : ZMod (p ^ (l + 1))) • ((p ^ l : ℕ) : ZMod (p ^ (l + 1))) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (zop (p ^ (l + 1)) α β) k, Module.End.mul_apply, ih, _root_.map_add, _root_.map_smul,
        _root_.map_smul, hZv, hZw]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at hqq ⊢
      linear_combination ((k : ZMod (p ^ (l + 1))) * w' i) * hqq
  have hp := key p
  rw [zop_pow_apply] at hp
  rw [zop_apply, hp]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, hpq, zero_mul, add_zero]

theorem rel_zero_self (m n : ℕ) [NeZero m] : Rel m n 0 0 := by
  intro v _; simp

theorem rel_zero_zmul {m : ℕ} [NeZero m] {β : ℤ} (h : Rel m n 0 β) (c : ℤ) :
    Rel m n 0 (c * β) := by
  rcases Int.eq_nat_or_neg c with ⟨k, rfl | rfl⟩
  · simpa using rel_mul h k
  · have := rel_sub le_rfl (rel_zero_self m n) (by simpa using rel_mul h k)
    simpa using this

theorem rel_zero_n_mul (m : ℕ) [NeZero m] (j : ℤ) : Rel m n 0 ((n : ℤ) * j) := by
  intro v _
  rw [Function.iterate_zero_apply, shiftZPow_eq_of_modEq (b := 0), shiftZPow_zero]
  exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

/-- For `p ∤ n`, `H^j = I` on `K` modulo `p^l` (`l ≥ 1`) lifts to `p^(l+1)`. -/
theorem shift_lift {p l : ℕ} [NeZero p] (hl : 1 ≤ l) (hpn : Nat.Coprime p n) {j : ℤ}
    (h : Rel (p ^ l) n 0 j) : Rel (p ^ (l + 1)) n 0 j := by
  have h1 := rel_lift hl h
  rw [mul_zero] at h1
  have h2 := rel_zero_n_mul (n := n) (p ^ (l + 1)) j
  have hb : ((Nat.gcd p n : ℕ) : ℤ) = p * Nat.gcdA p n + n * Nat.gcdB p n := Nat.gcd_eq_gcd_ab p n
  rw [hpn.gcd_eq_one, Nat.cast_one] at hb
  have h3 := rel_add (rel_zero_zmul h1 (Nat.gcdA p n)) (rel_zero_zmul h2 (Nat.gcdB p n))
  have e : Nat.gcdA p n * ((p : ℤ) * j) + Nat.gcdB p n * ((n : ℤ) * j) = j := by
    linear_combination (-j) * hb
  rwa [e, add_zero] at h3

end Lift

section Levels

variable {n : ℕ}

/-- `p ∤ 2n`: comparison of levels `p` and `p²`. `P₂ ∈ {P₁, p P₁}`, and the first return is
multiplied by `p` exactly when the period is. -/
theorem lift_levels {p : ℕ} [NeZero p] (hp : p.Prime) (hpn : ¬ p ∣ 2 * n) {a₁ a₂ : ℕ}
    (ha₁ : IsLeast (retSet p n) a₁) (ha₂ : IsLeast (retSet (p ^ 2) n) a₂) :
    (maxPer (p ^ 2) n = maxPer p n ∨ maxPer (p ^ 2) n = p * maxPer p n) ∧
    (a₂ = p * a₁ ↔ maxPer (p ^ 2) n = p * maxPer p n) := by
  have hpn' : ¬ p ∣ n := fun h => hpn (dvd_mul_of_dvd_right h 2)
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn'
  have hpos1 : 0 < a₁ := ha₁.1.1
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨β₁, hβ₁⟩ := ha₁.1.2
  obtain ⟨β₂, hβ₂⟩ := ha₂.1.2
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hβ₁' : Rel (p ^ 1) n a₁ β₁ := rel_of_eq (pow_one p).symm hβ₁
  -- a₁ ∣ a₂ ∣ p a₁
  have h12 : a₁ ∣ a₂ := first_dvd ha₁ (rel_cast hdvd hβ₂)
  have h21 : a₂ ∣ p * a₁ := first_dvd ha₂ (rel_lift le_rfl hβ₁')
  obtain ⟨d, hd⟩ := h12
  have hdp : d ∣ p := by
    rw [hd, mul_comm p] at h21; exact Nat.dvd_of_mul_dvd_mul_left hpos1 h21
  -- P₁ ∣ P₂ ∣ p P₁
  have hP1pos : 0 < maxPer p n := maxPer_pos p n
  have hP12 : maxPer p n ∣ maxPer (p ^ 2) n := maxPer_dvd_of_dvd hdvd
  have hP21 : maxPer (p ^ 2) n ∣ p * maxPer p n := by
    have := rel_lift (n := n) le_rfl (rel_of_eq (pow_one p).symm (rel_maxPer (m := p) (n := n)))
    rw [mul_zero] at this
    exact (rel_zero_iff _).mp this
  obtain ⟨e, he⟩ := hP12
  have hep : e ∣ p := by
    rw [he, mul_comm p] at hP21; exact Nat.dvd_of_mul_dvd_mul_left hP1pos hP21
  have hPalt : maxPer (p ^ 2) n = maxPer p n ∨ maxPer (p ^ 2) n = p * maxPer p n := by
    rcases (Nat.dvd_prime hp).mp hep with rfl | rfl
    · left; rw [he, mul_one]
    · right; rw [he, mul_comm]
  refine ⟨hPalt, ?_⟩
  -- k = P₁ / a₁ divides n
  obtain ⟨k, hk⟩ := first_dvd_maxPer ha₁
  have hkn : k ∣ n := by
    have h1 := rel_mul hβ₁ n
    have h2 : Rel p n (n * a₁) 0 :=
      rel_congr (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)) h1
    have h3 := (rel_zero_iff _).mp h2
    rw [hk, mul_comm n] at h3
    exact Nat.dvd_of_mul_dvd_mul_left hpos1 h3
  constructor
  · intro h
    rcases hPalt with hP | hP
    · exfalso
      have h1 : a₂ ∣ maxPer (p ^ 2) n := first_dvd_maxPer ha₂
      rw [hP, hk, h, mul_comm p] at h1
      have h2 : p ∣ k := Nat.dvd_of_mul_dvd_mul_left hpos1 h1
      exact hpn' (h2.trans hkn)
    · exact hP
  · intro hP
    rcases (Nat.dvd_prime hp).mp hdp with rfl | rfl
    · exfalso
      rw [mul_one] at hd
      subst hd
      have h1 : Rel (p ^ 2) n (maxPer p n) (k * β₂) := by
        have := rel_mul hβ₂ k
        rwa [mul_comm k, ← hk] at this
      have h2 : Rel p n 0 (k * β₂ - 0) := rel_shift_eq (rel_cast hdvd h1) rel_maxPer
      have h3 : Rel (p ^ 2) n 0 (k * β₂ - 0) := shift_lift le_rfl hcop (rel_of_eq (pow_one p).symm h2)
      have h4 := rel_add h1 (rel_zero_zmul h3 (-1))
      have e4 : (k : ℤ) * β₂ + -1 * ((k : ℤ) * β₂ - 0) = 0 := by ring
      rw [add_zero, e4, rel_zero_iff, hP] at h4
      have := Nat.le_of_dvd hP1pos h4
      nlinarith
    · rw [hd, mul_comm]

end Levels

end DucciI
