/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Core

/-!
# Ducci I: the identity D^((p^f-1)p^(l-1)) = H^(-p^(l-1))

For `n ≥ 2`, a prime `p` and `f ≥ 1` with `p^f ≡ -1 (mod n)`, the Ducci map `D` and the cyclic shift
`H` on the cyclic part `K` of `ℤ_{p^l}^n` satisfy `D^((p^f-1)p^(l-1)) = H^(-p^(l-1))`; `ℤ_{p^l}^n`
is `H`-closed, and `K` is everything when `n` and `p` are odd.

## Main results

* `DucciI.thm_ext`: the identity on `K(ℤ_{p^l}^n)`, `H`-closedness, and `K = ℤ_{p^l}^n` for `n`, `p` odd
* `DucciI.ext_identity`: the identity `D^((p^f-1)p^(l-1)) = H^(-p^(l-1))` on tuples

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

/-- The submodule of tuples with `D^(maxPer) u = u` (the cyclic part `K`). -/
noncomputable def stable (m n : ℕ) [NeZero m] :
    Submodule (ZMod m) (Fin n → ZMod m) where
  carrier := {u | (map^[maxPer m n]) u = u}
  zero_mem' := map_iterate_zero _
  add_mem' := by
    intro u v hu hv
    change (map^[maxPer m n]) u = u at hu
    change (map^[maxPer m n]) v = v at hv
    change (map^[maxPer m n]) (u + v) = u + v
    rw [map_iterate_add, hu, hv]
  smul_mem' := by
    intro a u hu
    change (map^[maxPer m n]) u = u at hu
    change (map^[maxPer m n]) (a • u) = a • u
    rw [map_iterate_smul, hu]

/-- `H` restricted to `K`. -/
noncomputable def shiftOnStable (m n : ℕ) [NeZero m] :
    Module.End (ZMod m) (stable m n) :=
  (shiftLinear (R := ZMod m)).restrict fun u hu => by
    change (map^[maxPer m n]) u = u at hu
    change (map^[maxPer m n]) (shift u) = shift u
    rw [← shiftZPow_one, map_iterate_shiftZPow, hu]

theorem coe_shiftOnStable {m n : ℕ} [NeZero m] (v : stable m n) :
    (shiftOnStable m n v : Fin n → ZMod m) = shift v := rfl

theorem coe_D_onStable {m n : ℕ} [NeZero m] (v : stable m n) :
    (((1 + shiftOnStable m n) v : stable m n) : Fin n → ZMod m) = map v := rfl

theorem coe_pow_onStable {m n : ℕ} [NeZero m]
    (F : Module.End (ZMod m) (stable m n)) (f : (Fin n → ZMod m) → (Fin n → ZMod m))
    (hf : ∀ v : stable m n, (F v : Fin n → ZMod m) = f v)
    (k : ℕ) (v : stable m n) :
    ((F ^ k) v : Fin n → ZMod m) = (f^[k]) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, hf, ih, Function.iterate_succ_apply']

theorem shiftOnStable_pow {m n : ℕ} [NeZero m] :
    shiftOnStable m n ^ n = 1 := by
  ext v : 1
  apply Subtype.ext
  rw [coe_pow_onStable _ _ coe_shiftOnStable]
  exact shift_iterate_self (v : Fin n → ZMod m)

theorem D_onStable_pow {m n : ℕ} [NeZero m] :
    (1 + shiftOnStable m n) ^ maxPer m n = 1 := by
  ext v : 1
  apply Subtype.ext
  rw [coe_pow_onStable _ _ coe_D_onStable]
  exact v.property

theorem mem_stable_iff {m n : ℕ} [NeZero m] (v : Fin n → ZMod m) :
    v ∈ stable m n ↔ v ∈ cycleSubgroup m n :=
  (mem_cycleSubgroup_iff_iterate_maxPer_eq v).symm

/-- The identity `D^((p^f-1)p^(l-1)) = H^(-p^(l-1))` on `K(ℤ_{p^l}^n)`, for tuples. -/
theorem ext_identity {n p f l : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hf : 1 ≤ f) (hl : 1 ≤ l)
    (hmod : ((p : ℤ) ^ f) ≡ -1 [ZMOD n]) :
    ∀ v ∈ @cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩,
      (map^[(p ^ f - 1) * p ^ (l - 1)]) v = shiftZPow (-((p : ℤ) ^ (l - 1))) v := by
  intro v hv
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : n ∣ p ^ f + 1 := by
    have hmod' : ((p : ℤ) ^ f) + 1 ≡ 0 [ZMOD n] := by
      simpa using hmod.add (Int.ModEq.refl 1)
    have hdvd' := Int.modEq_zero_iff_dvd.mp hmod'
    exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      using hdvd')
  let H := shiftOnStable (p ^ (k + 1)) n
  have hcore := extInRing hp hf k n (by omega) hdvd H shiftOnStable_pow
    (maxPer (p ^ (k + 1)) n) (maxPer_pos _ _) D_onStable_pow
  let w : stable (p ^ (k + 1)) n := ⟨v, (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv⟩
  have heval := congrArg (fun F : Module.End (ZMod (p ^ (k + 1))) (stable (p ^ (k + 1)) n) =>
    (F w : Fin n → ZMod (p ^ (k + 1)))) hcore
  simp only [Module.End.mul_apply, Module.End.one_apply] at heval
  have hHp := coe_pow_onStable H shift coe_shiftOnStable (p ^ k) w
  have hD := coe_pow_onStable (1 + H) map coe_D_onStable ((p ^ f - 1) * p ^ k)
    ((H ^ (p ^ k)) w)
  rw [hD, hHp] at heval
  change (map^[(p ^ f - 1) * p ^ k]) ((shift^[p ^ k]) v) = v at heval
  rw [← shiftZPow_ofNat, map_iterate_shiftZPow] at heval
  have h2 := congrArg (shiftZPow (-((p ^ k : ℕ) : ℤ))) heval
  rw [shiftZPow_neg_cancel] at h2
  rw [Nat.add_sub_cancel, h2]
  push_cast
  rfl

/-- An exponent coprime to `n` realizing `D^α = H^β` on `K` makes the tuple space `H`-closed. -/
theorem isHClosed_of_relation {m n : ℕ} [NeZero m] (hn : 2 ≤ n) {α : ℕ} (hα : 0 < α) {β : ℤ}
    (hcop : Nat.Coprime β.natAbs n)
    (h : ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v) : IsHClosed m n := by
  rw [isHClosed_def]
  intro u
  rw [isHClosedSeq_iff_exists_iterate_eq_shiftZPow_coprime hn]
  have hnpos : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨α, hα, β % n, ?_, Int.emod_lt_of_pos _ hnpos, ?_, ?_⟩
  · have := Int.emod_nonneg β hnpos.ne'
    omega
  · have : (β % n).gcd n = β.gcd n := Int.gcd_emod β n
    exact this.trans hcop
  · intro v hv
    have hv' : v ∈ cycleSubgroup m n := (mem_cycleAddSubgroup_iff v).mpr ⟨u, hv⟩
    rw [h v hv']
    exact shiftZPow_eq_of_modEq (Int.mod_modEq β n).symm v

/-- The identity `D^((p^f-1)p^(l-1)) = H^(-p^(l-1))` on `K(ℤ_{p^l}^n)`, and `ℤ_{p^l}^n` is `H`-closed. -/
theorem thm_ext_aux {n p f l : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hf : 1 ≤ f) (hl : 1 ≤ l)
    (hmod : ((p : ℤ) ^ f) ≡ -1 [ZMOD n]) :
    (∀ v ∈ @cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩,
      (map^[(p ^ f - 1) * p ^ (l - 1)]) v = shiftZPow (-((p : ℤ) ^ (l - 1))) v) ∧
    IsHClosed (p ^ l) n := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  refine ⟨ext_identity (by omega) hp hf hl hmod, ?_⟩
  have hdvd : n ∣ p ^ f + 1 := by
    have hmod' : ((p : ℤ) ^ f) + 1 ≡ 0 [ZMOD n] := by
      simpa using hmod.add (Int.ModEq.refl 1)
    have hdvd' := Int.modEq_zero_iff_dvd.mp hmod'
    exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      using hdvd')
  have hpn : Nat.Coprime p n := by
    have h0 : Nat.Coprime (p ^ f + 1) (p ^ f) := by simp
    have h1 : Nat.Coprime n (p ^ f) := Nat.Coprime.coprime_dvd_left hdvd h0
    exact (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) h1).symm
  refine isHClosed_of_relation hn (α := (p ^ f - 1) * p ^ (l - 1)) ?_ (β := -((p : ℤ) ^ (l - 1))) ?_
    (ext_identity (by omega) hp hf hl hmod)
  · have h2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    exact Nat.mul_pos (by omega) (pow_pos hp.pos _)
  · rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
    exact (hpn.pow_left _)


/-- An injective self-map of a finite type has every point periodic. -/
theorem periodic_of_injective {X : Type*} [Finite X] {f : X → X} (hf : Function.Injective f)
    (x : X) : ∃ k, 0 < k ∧ (f^[k]) x = x := by
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  let e : Equiv.Perm X := Equiv.ofBijective f hb
  have hk : 0 < orderOf e := orderOf_pos e
  refine ⟨orderOf e, hk, ?_⟩
  have h1 : (e ^ orderOf e) x = x := by rw [pow_orderOf_eq_one]; rfl
  have h2 : ∀ (k : ℕ) (y : X), (e ^ k) y = (f^[k]) y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]
      rfl
  rw [← h2]; exact h1

/-- For `n` and `p` odd, `D` is injective on `ℤ_{p^l}^n`. -/
theorem map_injective_of_odd {n p l : ℕ} (hn : Odd n) (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Injective (map : (Fin n → ZMod (p ^ l)) → (Fin n → ZMod (p ^ l))) := by
  have h2 : IsUnit (2 : ZMod (p ^ l)) := by
    have := (ZMod.isUnit_iff_coprime 2 (p ^ l)).mpr
      (Nat.Coprime.pow_right l ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)))
    simpa using this
  intro a b hab
  have hd : map (a - b) = 0 := by rw [Papers.arxiv_2502_03345.map_sub, hab, sub_self]
  suffices hz : a - b = 0 from sub_eq_zero.mp hz
  set d := a - b with hdd
  have hs : shift d = -d := by
    have : d + shift d = 0 := by rw [← map_eq_add_shift]; exact hd
    exact eq_neg_of_add_eq_zero_right this
  have hj : ∀ j : ℕ, (shift^[j]) d = (-1 : ZMod (p ^ l)) ^ j • d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, shift_smul, hs, pow_succ]
      simp
  have hn1 : (-1 : ZMod (p ^ l)) ^ n = -1 := hn.neg_one_pow
  have h3 := hj n
  rw [shift_iterate_self, hn1] at h3
  have h4 : (2 : ZMod (p ^ l)) • d = 0 := by
    have : d = -d := by simpa using h3
    rw [two_smul]
    nth_rewrite 1 [this]
    simp
  ext i
  have := congrFun h4 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (h2.mul_right_eq_zero).mp this


/-- For `n` and `p` odd, every point is periodic: `K = ℤ_{p^l}^n`. -/
theorem cycleSubgroup_eq_top_of_odd {n p l : ℕ} (hn : Odd n) (hp : p.Prime) (hp2 : p ≠ 2) :
    @cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩ = ⊤ := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  rw [eq_top_iff]
  intro v _
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  obtain ⟨k, hk, h⟩ := periodic_of_injective (map_injective_of_odd hn hp hp2) v
  exact ⟨k, hk, h⟩

/-- Let `n ≥ 2`, `p` prime, `f ≥ 1` with `p^f ≡ -1 (mod n)`, `l ≥ 1`. Then `D^((p^f-1)p^(l-1)) = H^(-p^(l-1))` on `K(ℤ_{p^l}^n)`, `ℤ_{p^l}^n` is `H`-closed, and if `n` and `p` are odd then `K = ℤ_{p^l}^n`. -/
theorem thm_ext {n p f l : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hf : 1 ≤ f) (hl : 1 ≤ l)
    (hmod : ((p : ℤ) ^ f) ≡ -1 [ZMOD n]) :
    (∀ v ∈ @cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩,
      (map^[(p ^ f - 1) * p ^ (l - 1)]) v = shiftZPow (-((p : ℤ) ^ (l - 1))) v) ∧
    IsHClosed (p ^ l) n ∧
    (Odd n → Odd p →
      @cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩ = ⊤) := by
  obtain ⟨h1, h2⟩ := thm_ext_aux hn hp hf hl hmod
  exact ⟨h1, h2, fun hno hpo => cycleSubgroup_eq_top_of_odd hno hp
    (by rintro rfl; exact absurd hpo (by decide))⟩

end DucciI
