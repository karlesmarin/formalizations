/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Lift1
public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Ducci I: divisibility by p on the cyclic part

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. The
submodules `π^j M`, the binomial step (if `Y` maps everything into `p^k M` then `(1+Y)^p - 1` maps
into `p^(k+1) M` for `p ≥ 3`), purity of `K`, torsion in `ℤ_{p^e}`, and the bridge between `D^α = I`
on `K(ℤ_{p^j}^n)` and `D^α - 1` mapping `K(ℤ_{p^e}^n)` into `p^j K`.

## Main results

* `DucciI.binom_step`: binomial step for `p ≥ 3`
* `DucciI.purity`: if `c • w ∈ K` then `c • w = c • w'` for some `w' ∈ K`
* `DucciI.bridge`: `D^α = I` on `K(ℤ_{p^j}^n)` iff `D^α - 1` maps `K(ℤ_{p^e}^n)` into `p^j K`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345
open scoped ArithmeticFunction.Omega

namespace DucciI

section PDiv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The submodule `π^j M`. -/
def pdiv (π : R) (j : ℕ) : Submodule R M :=
  LinearMap.range ((π ^ j) • (LinearMap.id : M →ₗ[R] M))

theorem mem_pdiv {π : R} {j : ℕ} {x : M} : x ∈ (pdiv π j : Submodule R M) ↔ ∃ w, x = π ^ j • w := by
  simp only [pdiv, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩

theorem pdiv_anti {π : R} {j j' : ℕ} (h : j ≤ j') :
    (pdiv π j' : Submodule R M) ≤ pdiv π j := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_pdiv.mp hx
  refine mem_pdiv.mpr ⟨π ^ (j' - j) • w, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem smul_mem_pdiv {π : R} {j : ℕ} {x : M} (hx : x ∈ (pdiv π j : Submodule R M)) (i : ℕ) :
    π ^ i • x ∈ (pdiv π (j + i) : Submodule R M) := by
  obtain ⟨w, rfl⟩ := mem_pdiv.mp hx
  exact mem_pdiv.mpr ⟨w, by rw [smul_smul, ← pow_add, add_comm]⟩

theorem pow_mem_pdiv {π : R} {k : ℕ} (Y : Module.End R M)
    (hY : ∀ y, Y y ∈ (pdiv π k : Submodule R M)) :
    ∀ m y, (Y ^ m) y ∈ (pdiv π (m * k) : Submodule R M) := by
  intro m
  induction m with
  | zero => intro y; exact mem_pdiv.mpr ⟨y, by simp⟩
  | succ m ih =>
    intro y
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨w, hw⟩ := mem_pdiv.mp (ih y)
    rw [hw, LinearMap.map_smul]
    have := smul_mem_pdiv (hY w) (m * k)
    rwa [show k + m * k = (m + 1) * k by ring] at this

/-- Binomial step: if `Y` maps everything into `p^k M` (`k ≥ 1`, `p ≥ 3` prime), then
`(1 + Y)^p y - y - p Y y ∈ p^(k+2) M`. -/
theorem binom_step {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) (Y : Module.End R M)
    (hY : ∀ y, Y y ∈ (pdiv (p : R) k : Submodule R M)) (y : M) :
    ((Y + 1) ^ p) y - y - (p : R) • Y y ∈ (pdiv (p : R) (k + 2) : Submodule R M) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hexp : ((Y + 1) ^ (q + 2)) y =
      ∑ m ∈ Finset.range (q + 2 + 1), (q + 2).choose m • (Y ^ m) y := by
    rw [(Commute.one_right Y).add_pow, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, _root_.map_nsmul]
  rw [hexp, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, one_smul,
    Module.End.one_apply, zero_add]
  have hc : ((q + 2 : ℕ) : R) • Y y = (q + 2) • Y y := Nat.cast_smul_eq_nsmul R (q + 2) (Y y)
  rw [hc]
  have e : ∑ m ∈ Finset.range q.succ, (q + 2).choose (m + 1 + 1) • (Y ^ (m + 1 + 1)) y +
      (q + 2) • Y y + y - y - (q + 2) • Y y =
      ∑ m ∈ Finset.range q.succ, (q + 2).choose (m + 1 + 1) • (Y ^ (m + 1 + 1)) y := by abel
  rw [e]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hm' : m < q + 1 := Finset.mem_range.mp hm
  have hx := pow_mem_pdiv Y hY (m + 1 + 1) y
  by_cases hlt : m < q
  · have hdvd : q + 2 ∣ (q + 2).choose (m + 1 + 1) :=
      Nat.Prime.dvd_choose_self hp (by omega) (by omega)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul R (q + 2)]
    have h1 := smul_mem_pdiv hx 1
    rw [pow_one] at h1
    have h2 : k + 2 ≤ (m + 1 + 1) * k + 1 := by nlinarith
    exact nsmul_mem (pdiv_anti h2 h1) c
  · have h2 : k + 2 ≤ (m + 1 + 1) * k := by
      have : m = q := by omega
      subst this
      nlinarith
    exact nsmul_mem (pdiv_anti h2 hx) _

end PDiv

section Levels

variable {n : ℕ}

/-- Purity of `K`: if `c • w ∈ K` then `c • w = c • w'` with `w' ∈ K`. -/
theorem purity {m : ℕ} [NeZero m] (c : ZMod m) (w : Fin n → ZMod m)
    (h : c • w ∈ cycleSubgroup m n) : ∃ w' ∈ cycleSubgroup m n, c • w = c • w' := by
  set N := maxPer m n * (n * Ω m + 1)
  have hN : n * Ω m ≤ N := by
    have := maxPer_pos m n
    calc n * Ω m ≤ n * Ω m + 1 := Nat.le_succ _
      _ ≤ maxPer m n * (n * Ω m + 1) := Nat.le_mul_of_pos_left _ this
  refine ⟨(map^[N]) w, ?_, ?_⟩
  · have : (map^[N]) w ∈ {x | ∃ y, (map^[N]) y = x} := ⟨w, rfl⟩
    rw [lem_stable m n N hN] at this
    exact this
  · rw [← map_iterate_smul, Function.iterate_mul]
    exact (Function.iterate_fixed ((mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp h) _).symm

/-- Torsion in `ℤ_{p^e}`: `p^a z = 0` with `a ≤ e` forces `z ∈ p^(e-a) ℤ_{p^e}`. -/
theorem zmod_torsion {p e a : ℕ} [NeZero p] (ha : a ≤ e) (z : ZMod (p ^ e))
    (h : (p : ZMod (p ^ e)) ^ a * z = 0) : ∃ t : ZMod (p ^ e), z = (p : ZMod (p ^ e)) ^ (e - a) * t := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h' : p ^ a * p ^ (e - a) ∣ p ^ a * z.val := by rwa [← pow_add, Nat.add_sub_cancel' ha]
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp0 a) h'
  refine ⟨(t : ZMod (p ^ e)), ?_⟩
  rw [← ZMod.natCast_zmod_val z, ht, Nat.cast_mul, Nat.cast_pow]

/-- `D` on `K = stable (p^e) n`. -/
noncomputable abbrev dOp (m n : ℕ) [NeZero m] : Module.End (ZMod m) (stable m n) :=
  1 + shiftOnStable m n

theorem coe_dOp_pow_sub {m : ℕ} [NeZero m] (α : ℕ) (x : stable m n) :
    (((dOp m n ^ α - 1) x : stable m n) : Fin n → ZMod m) = (map^[α]) (x : Fin n → ZMod m) - x := by
  rw [LinearMap.sub_apply, Submodule.coe_sub, Module.End.one_apply,
    coe_pow_onStable _ _ coe_D_onStable]

/-- Bridge: `D^α = I` on `K(ℤ_{p^j}^n)` iff `D^α - 1` maps `K(ℤ_{p^e}^n)` into `p^j K`. -/
theorem bridge {p e j : ℕ} [NeZero p] (hj : j ≤ e) (α : ℕ) :
    (∀ x : stable (p ^ e) n, (dOp (p ^ e) n ^ α - 1) x ∈
        (pdiv (p : ZMod (p ^ e)) j : Submodule _ (stable (p ^ e) n))) ↔
      maxPer (p ^ j) n ∣ α := by
  have hd : p ^ j ∣ p ^ e := pow_dvd_pow p hj
  rw [← rel_zero_iff]
  constructor
  · intro h v hv
    obtain ⟨x0, hx0, rfl⟩ := castK_surj hd hv
    obtain ⟨w, hw⟩ := mem_pdiv.mp (h ⟨x0, (mem_stable_iff x0).mpr hx0⟩)
    have hw' := congrArg Subtype.val hw
    rw [coe_dOp_pow_sub, Submodule.coe_smul] at hw'
    have hc := congrArg (castTuple (n := n) hd) hw'
    rw [_root_.map_sub, ← map_iterate_castTuple] at hc
    rw [shiftZPow_zero, ← sub_eq_zero, hc]
    funext i
    simp only [castTuple_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, _root_.map_mul,
      _root_.map_pow, map_natCast]
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  · intro h x
    have hx : (x : Fin n → ZMod (p ^ e)) ∈ cycleSubgroup (p ^ e) n := (mem_stable_iff _).mp x.2
    have h1 : castTuple hd ((map^[α]) (x : Fin n → ZMod (p ^ e)) - (x : Fin n → ZMod (p ^ e))) =
        0 := by
      rw [_root_.map_sub, ← map_iterate_castTuple, h _ (cast_cycle' hd _ hx), shiftZPow_zero,
        sub_self]
    obtain ⟨w, hw⟩ := castTuple_eq_zero hd _ h1
    have hK : ((p ^ j : ℕ) : ZMod (p ^ e)) • w ∈ cycleSubgroup (p ^ e) n := by
      rw [← hw]
      exact sub_mem (map_iterate_mem hx α) hx
    obtain ⟨w', hw'K, hw'⟩ := purity _ w hK
    refine mem_pdiv.mpr ⟨⟨w', (mem_stable_iff w').mpr hw'K⟩, ?_⟩
    apply Subtype.ext
    rw [coe_dOp_pow_sub, Submodule.coe_smul, hw, hw', Nat.cast_pow]

end Levels

end DucciI
