/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Lift2

/-!
# Ducci I: exact lifting step and growth of the period

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. If
`D^α - 1` maps `K` into `p^k K` but not into `p^(k+1) K`, then `D^(pα) - 1` maps into `p^(k+1) K`
exactly; iterating gives the form of Breuer's growth theorem used by the proposition on first
returns from `p` to `p^2`.

## Main results

* `DucciI.exact_step`: exact lifting step
* `DucciI.exact_iter`: iterated exact lifting step
* `DucciI.breuer_growth`: Breuer's growth theorem in the form used by the proposition on first returns from `p` to `p^2`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345
open scoped ArithmeticFunction.Omega

namespace DucciI

section Exact

variable {n p e : ℕ} [NeZero p]

/-- Torsion on `K`: `p^a x ∈ p^(a+1) K` with `a + 1 ≤ e` forces `x ∈ p K`. -/
theorem torsion_K {a : ℕ} (ha : a + 1 ≤ e) (x : stable (p ^ e) n)
    (h : (p : ZMod (p ^ e)) ^ a • x ∈
      (pdiv (p : ZMod (p ^ e)) (a + 1) : Submodule _ (stable (p ^ e) n))) :
    x ∈ (pdiv (p : ZMod (p ^ e)) 1 : Submodule _ (stable (p ^ e) n)) := by
  obtain ⟨y, hy⟩ := mem_pdiv.mp h
  have hy' := congrArg Subtype.val hy
  simp only [Submodule.coe_smul] at hy'
  have hcoord : ∀ i, ∃ t : ZMod (p ^ e), (x : Fin n → ZMod (p ^ e)) i =
      (p : ZMod (p ^ e)) * ((y : Fin n → ZMod (p ^ e)) i + (p : ZMod (p ^ e)) ^ (e - a - 1) * t) := by
    intro i
    have hi := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have h0 : (p : ZMod (p ^ e)) ^ a *
        ((x : Fin n → ZMod (p ^ e)) i - (p : ZMod (p ^ e)) * (y : Fin n → ZMod (p ^ e)) i) = 0 := by
      rw [mul_sub, hi]; ring
    obtain ⟨t, ht⟩ := zmod_torsion (by omega : a ≤ e) _ h0
    refine ⟨t, ?_⟩
    have hea : e - a = (e - a - 1) + 1 := by omega
    rw [hea, pow_succ] at ht
    linear_combination ht
  choose t ht using hcoord
  set w : Fin n → ZMod (p ^ e) := fun i =>
    (y : Fin n → ZMod (p ^ e)) i + (p : ZMod (p ^ e)) ^ (e - a - 1) * t i with hwdef
  have hxw : (x : Fin n → ZMod (p ^ e)) = (p : ZMod (p ^ e)) • w := funext fun i => by
    rw [ht i]; rfl
  have hK : (p : ZMod (p ^ e)) • w ∈ cycleSubgroup (p ^ e) n := by
    rw [← hxw]; exact (mem_stable_iff _).mp x.2
  obtain ⟨w', hw'K, hw'⟩ := purity _ _ hK
  refine mem_pdiv.mpr ⟨⟨w', (mem_stable_iff w').mpr hw'K⟩, ?_⟩
  apply Subtype.ext
  rw [Submodule.coe_smul, pow_one, ← hw', hxw]

/-- Exact lifting step: if `D^α - 1` maps `K` into `p^k K` but not into `p^(k+1) K`, then
`D^(αp) - 1` maps `K` into `p^(k+1) K` but not into `p^(k+2) K` (`p ≥ 3`, `k ≥ 1`,
`k + 2 ≤ e`). -/
theorem exact_step (hp : p.Prime) (hp3 : 3 ≤ p) {k α : ℕ} (hk : 1 ≤ k) (hke : k + 2 ≤ e)
    (hall : ∀ x : stable (p ^ e) n, (dOp (p ^ e) n ^ α - 1) x ∈
      (pdiv (p : ZMod (p ^ e)) k : Submodule _ (stable (p ^ e) n)))
    (hex : ∃ x : stable (p ^ e) n, (dOp (p ^ e) n ^ α - 1) x ∉
      (pdiv (p : ZMod (p ^ e)) (k + 1) : Submodule _ (stable (p ^ e) n))) :
    (∀ x : stable (p ^ e) n, (dOp (p ^ e) n ^ (α * p) - 1) x ∈
      (pdiv (p : ZMod (p ^ e)) (k + 1) : Submodule _ (stable (p ^ e) n))) ∧
    (∃ x : stable (p ^ e) n, (dOp (p ^ e) n ^ (α * p) - 1) x ∉
      (pdiv (p : ZMod (p ^ e)) (k + 2) : Submodule _ (stable (p ^ e) n))) := by
  set Y := dOp (p ^ e) n ^ α - 1 with hYdef
  have hpow : dOp (p ^ e) n ^ (α * p) = (Y + 1) ^ p := by
    rw [hYdef, pow_mul]; congr 1; abel
  have happ : ∀ x, (dOp (p ^ e) n ^ (α * p) - 1) x = ((Y + 1) ^ p) x - x := by
    intro x; rw [hpow, LinearMap.sub_apply, Module.End.one_apply]
  have hb := fun x => binom_step (R := ZMod (p ^ e)) hp hp3 hk Y hall x
  constructor
  · intro x
    rw [happ]
    have h1 := hb x
    have h2 : (p : ZMod (p ^ e)) • Y x ∈
        (pdiv (p : ZMod (p ^ e)) (k + 1) : Submodule _ (stable (p ^ e) n)) := by
      have := smul_mem_pdiv (hall x) 1; rwa [pow_one] at this
    have := add_mem (pdiv_anti (by omega : k + 1 ≤ k + 2) h1) h2
    rwa [sub_add_cancel] at this
  · obtain ⟨x0, hx0⟩ := hex
    refine ⟨x0, fun hT => hx0 ?_⟩
    rw [happ] at hT
    have h3 : (p : ZMod (p ^ e)) • Y x0 ∈
        (pdiv (p : ZMod (p ^ e)) (k + 2) : Submodule _ (stable (p ^ e) n)) := by
      have := sub_mem hT (hb x0)
      rwa [sub_sub_cancel] at this
    obtain ⟨z, hz⟩ := mem_pdiv.mp (hall x0)
    rw [hz, smul_smul, ← pow_succ'] at h3
    have hz1 := torsion_K (a := k + 1) (by omega) z h3
    rw [hz]
    have := smul_mem_pdiv hz1 k
    rwa [add_comm] at this

theorem exact_iter (hp : p.Prime) (hp3 : 3 ≤ p) {α : ℕ}
    (hall : ∀ x : stable (p ^ e) n, (dOp (p ^ e) n ^ α - 1) x ∈
      (pdiv (p : ZMod (p ^ e)) 1 : Submodule _ (stable (p ^ e) n)))
    (hex : ∃ x : stable (p ^ e) n, (dOp (p ^ e) n ^ α - 1) x ∉
      (pdiv (p : ZMod (p ^ e)) 2 : Submodule _ (stable (p ^ e) n))) :
    ∀ j, j + 2 ≤ e →
      (∀ x : stable (p ^ e) n, (dOp (p ^ e) n ^ (α * p ^ j) - 1) x ∈
        (pdiv (p : ZMod (p ^ e)) (j + 1) : Submodule _ (stable (p ^ e) n))) ∧
      (∃ x : stable (p ^ e) n, (dOp (p ^ e) n ^ (α * p ^ j) - 1) x ∉
        (pdiv (p : ZMod (p ^ e)) (j + 2) : Submodule _ (stable (p ^ e) n))) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pow_zero, mul_one, zero_add]
    exact ⟨hall, hex⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have := exact_step hp hp3 (k := j + 1) (by omega) (by omega) h1 h2
    rw [pow_succ, ← mul_assoc]
    exact this

end Exact

section Growth

variable {n : ℕ}

theorem rel_lift_iter {p : ℕ} [NeZero p] {α : ℕ} (h : Rel (p ^ 1) n α 0) :
    ∀ i, Rel (p ^ (1 + i)) n (p ^ i * α) 0 := by
  intro i
  induction i with
  | zero =>
    rw [pow_zero, one_mul]
    exact rel_of_eq (by rw [add_zero]) h
  | succ i ih =>
    have := rel_lift (by omega : 1 ≤ 1 + i) ih
    rw [mul_zero, ← mul_assoc, ← pow_succ'] at this
    exact rel_of_eq (by rw [add_assoc]) this

/-- Breuer [Bre10, Thm. 8.2] in the form used by `prop:lift`: for an odd prime `p`, if the
period on `K` is multiplied by `p` from level `1` to level `2`, it is multiplied by `p` at every
level: `P_l = p^(l-1) P₁` for all `l ≥ 1`. -/
theorem breuer_growth {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (h2 : maxPer (p ^ 2) n = p * maxPer p n) :
    ∀ l, 1 ≤ l → maxPer (p ^ l) n = p ^ (l - 1) * maxPer p n := by
  intro l hl
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hP1 : 0 < maxPer p n := maxPer_pos p n
  have hP1' : maxPer (p ^ 1) n = maxPer p n := maxPer_of_eq (pow_one p)
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · have : l = 1 := by omega
    subst this
    rw [hP1', Nat.sub_self, pow_zero, one_mul]
  have hup : maxPer (p ^ l) n ∣ p ^ (l - 1) * maxPer p n := by
    have h0 : Rel (p ^ 1) n (maxPer p n) 0 := by rw [rel_zero_iff, hP1']
    have := rel_of_eq (show p ^ (1 + (l - 1)) = p ^ l by congr 1; omega) (rel_lift_iter h0 (l - 1))
    exact (rel_zero_iff _).mp this
  have hlow : maxPer p n ∣ maxPer (p ^ l) n := maxPer_dvd_of_dvd (dvd_pow_self p (by omega))
  have hall : ∀ x : stable (p ^ l) n, (dOp (p ^ l) n ^ (maxPer p n) - 1) x ∈
      (pdiv (p : ZMod (p ^ l)) 1 : Submodule _ (stable (p ^ l) n)) :=
    (bridge (by omega) _).mpr (by rw [hP1'])
  have hex : ∃ x : stable (p ^ l) n, (dOp (p ^ l) n ^ (maxPer p n) - 1) x ∉
      (pdiv (p : ZMod (p ^ l)) 2 : Submodule _ (stable (p ^ l) n)) := by
    by_contra hcon
    push Not at hcon
    have := (bridge (j := 2) hl2 _).mp hcon
    rw [h2] at this
    have := Nat.le_of_dvd hP1 this
    nlinarith
  obtain ⟨-, x, hx⟩ := exact_iter hp hp3 hall hex (l - 2) (by omega)
  rw [show l - 2 + 2 = l by omega] at hx
  have hnot : ¬ maxPer (p ^ l) n ∣ maxPer p n * p ^ (l - 2) := fun hd =>
    hx ((bridge (j := l) le_rfl _).mpr hd x)
  obtain ⟨d, hd⟩ := hlow
  rw [hd, mul_comm (p ^ (l - 1))] at hup
  have hd' : d ∣ p ^ (l - 1) := Nat.dvd_of_mul_dvd_mul_left hP1 hup
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd'
  rcases Nat.lt_or_ge i (l - 1) with hil | hil
  · exfalso
    apply hnot
    rw [hd]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega))
  · have : i = l - 1 := by omega
    rw [hd, this, mul_comm]

end Growth

end DucciI
