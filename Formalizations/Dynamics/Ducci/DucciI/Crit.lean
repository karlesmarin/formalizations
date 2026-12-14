/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.First
public import Mathlib.Data.ZMod.QuotientRing
public import Formalizations.Dynamics.Ducci.DucciI.CrtGen

/-!
# Ducci I: exact criterion for D^α = H^β by the Chinese remainder theorem

For `m = ∏ q_i` with pairwise coprime `q_i`, the relation `D^α = H^β` on `K(ℤ_m^n)` holds iff it
holds on the basic vector of every factor; each exponent set `A_i(β)` is empty or one class, a
solution exists iff the sets are nonempty and compatible modulo the gcds of the periods, and the
least `α ≥ 1` is the least positive CRT solution.

## Main results

* `DucciI.prop_crit_main`: `D^α = H^β` on `K(ℤ_m^n)` iff `α ∈ A_i(β)` for all `i`
* `DucciI.Aset_class`: `A_i(β)` is empty or a single class modulo the period of `g_i`
* `DucciI.prop_crit_exists`: a solution `α` exists iff all `A_i(β)` are nonempty and compatible modulo `gcd(P_i, P_j)`
* `DucciI.prop_crit_least`: the least `α ≥ 1` exists and is the least positive CRT solution

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section Crit

variable {ι : Type*} [Fintype ι] (q : ι → ℕ) {n : ℕ}

theorem crt_inj_pi (hq : Pairwise (Function.onFun Nat.Coprime q))
    {x y : Fin n → ZMod (∏ i, q i)}
    (h : ∀ i, castTuple (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) x =
      castTuple (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) y) : x = y := by
  funext j
  apply (ZMod.prodEquivPi q hq).injective
  funext i
  rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply]
  exact congrFun (h i) j

theorem crt_surj_pi (hq : Pairwise (Function.onFun Nat.Coprime q))
    (w : ∀ i, Fin n → ZMod (q i)) :
    ∃ v : Fin n → ZMod (∏ i, q i),
      ∀ i, castTuple (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) v = w i := by
  refine ⟨fun j => (ZMod.prodEquivPi q hq).symm (fun i => w i j), fun i => ?_⟩
  funext j
  rw [castTuple_apply]
  have h := ZMod.prodEquivPi_apply q hq ((ZMod.prodEquivPi q hq).symm (fun i => w i j)) i
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

variable [∀ i, NeZero (q i)] [NeZero (∏ i, q i)] [DecidableEq ι]

/-- `D^α = H^β` on `K(ℤ_m^n)`, `m = ∏ q_i` with the `q_i` pairwise coprime, iff it holds on the basic vector `g_i = D^N e₁` of each factor. -/
theorem prop_crit_main (hq : Pairwise (Function.onFun Nat.Coprime q)) (α : ℕ) (β : ℤ) :
    (∀ v ∈ cycleSubgroup (∏ i, q i) n, (map^[α]) v = shiftZPow β v) ↔
      ∀ i, (map^[α]) (gen (q i) n) = shiftZPow β (gen (q i) n) := by
  have hrel : ∀ i, ((map^[α]) (gen (q i) n) = shiftZPow β (gen (q i) n) ↔
      ∀ w ∈ cycleSubgroup (q i) n, (map^[α]) w = shiftZPow β w) := fun i =>
    (lem_basic (q i) n).2 α β
  simp only [hrel]
  constructor
  · intro h i w hw
    let w' : ∀ k, Fin n → ZMod (q k) := Function.update (fun _ => 0) i w
    obtain ⟨v, hv⟩ := crt_surj_pi q hq w'
    have hw'K : ∀ k, w' k ∈ cycleSubgroup (q k) n := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa [w'] using hw
      · simp only [w', Function.update_of_ne hk]; exact zero_mem _
    have hvK : v ∈ cycleSubgroup (∏ i, q i) n := by
      refine mem_cycleSubgroup_of_iterate_eq
        (k := ∏ k, maxPer (q k) n) (Finset.prod_pos fun k _ => maxPer_pos (q k) n) ?_
      apply crt_inj_pi q hq
      intro k
      rw [← map_iterate_castTuple, hv k]
      have hfix := (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp (hw'K k)
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => maxPer (q k) n) (Finset.mem_univ k)
      rw [hc, Function.iterate_mul]
      exact Function.iterate_fixed hfix c
    have := h v hvK
    have h2 := congrArg (castTuple (Finset.dvd_prod_of_mem q (Finset.mem_univ i))) this
    rw [← map_iterate_castTuple, ← shiftZPow_castTuple, hv i] at h2
    simpa [w'] using h2
  · intro h v hv
    apply crt_inj_pi q hq
    intro i
    rw [← map_iterate_castTuple, ← shiftZPow_castTuple]
    exact h i _ (cast_cycle' _ v hv)

/-- The set `A_i(β)` of exponents `α` with `D^α g_i = H^β g_i`. -/
def Aset (m n : ℕ) [NeZero m] (β : ℤ) : Set ℕ :=
  {α | (map^[α]) (gen m n) = shiftZPow β (gen m n)}

theorem iter_eq_iff_modEq (m n : ℕ) [NeZero m] (a b : ℕ) :
    (map^[a]) (gen m n) = (map^[b]) (gen m n) ↔ a ≡ b [MOD per (gen m n)] := by
  have hlen : len (gen m n) = 0 := (mem_cycleSubgroup_iff_len_eq_zero _).mp (gen_mem m n)
  have key : ∀ a d : ℕ, (map^[a + d]) (gen m n) = (map^[a]) (gen m n) ↔ per (gen m n) ∣ d :=
    fun a d => map_iterate_add_eq_iff_per_dvd (by omega)
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [eq_comm, key, Nat.modEq_iff_dvd' h]
    simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [key, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]
    simp


/-- `A_i(β)` is empty or a single class modulo `P_i = per g_i`. -/
theorem Aset_class (m n : ℕ) [NeZero m] (β : ℤ) {a : ℕ} (ha : a ∈ Aset m n β) (b : ℕ) :
    b ∈ Aset m n β ↔ b ≡ a [MOD per (gen m n)] := by
  rw [← iter_eq_iff_modEq]
  have : (map^[a]) (gen m n) = shiftZPow β (gen m n) := ha
  change (map^[b]) (gen m n) = shiftZPow β (gen m n) ↔ _
  rw [this]

/-- Existence criterion: some `α` has `D^α = H^β` on `K(ℤ_m^n)` iff every `A_i(β)` is nonempty and `A_i(β) ≡ A_j(β) (mod gcd(P_i, P_j))`. -/
theorem prop_crit_exists (hq : Pairwise (Function.onFun Nat.Coprime q)) (β : ℤ) :
    (∃ α : ℕ, ∀ v ∈ cycleSubgroup (∏ i, q i) n, (map^[α]) v = shiftZPow β v) ↔
      (∀ i, (Aset (q i) n β).Nonempty) ∧
      ∀ i j, ∀ a ∈ Aset (q i) n β, ∀ b ∈ Aset (q j) n β,
        a ≡ b [MOD Nat.gcd (per (gen (q i) n)) (per (gen (q j) n))] := by
  constructor
  · rintro ⟨α, hα⟩
    have hA := (prop_crit_main q hq α β).mp hα
    refine ⟨fun i => ⟨α, hA i⟩, fun i j a ha b hb => ?_⟩
    have h1 := (Aset_class (q i) n β ha α).mp (hA i)
    have h2 := (Aset_class (q j) n β hb α).mp (hA j)
    have h1' := Nat.ModEq.of_dvd (Nat.gcd_dvd_left (per (gen (q i) n)) (per (gen (q j) n))) h1
    have h2' := Nat.ModEq.of_dvd (Nat.gcd_dvd_right (per (gen (q i) n)) (per (gen (q j) n))) h2
    exact h1'.symm.trans h2'
  · rintro ⟨hne, hcomp⟩
    choose a ha using hne
    obtain ⟨x, hx⟩ := gen_crt (Finset.univ : Finset ι) (fun i => per (gen (q i) n)) a
      (fun i _ => per_pos _) (fun i _ j _ => hcomp i j (a i) (ha i) (a j) (ha j))
    refine ⟨x, (prop_crit_main q hq x β).mpr fun i => ?_⟩
    exact ((Aset_class (q i) n β (ha i) x).mpr (hx i (Finset.mem_univ i)))

/-- When there is a solution, the least `α ≥ 1` exists (it is the least positive solution of the CRT system `α ∈ A_i(β)`). -/
theorem prop_crit_least (hq : Pairwise (Function.onFun Nat.Coprime q)) (β : ℤ)
    (h : ∃ α : ℕ, ∀ v ∈ cycleSubgroup (∏ i, q i) n, (map^[α]) v = shiftZPow β v) :
    ∃ α₀, IsLeast {α : ℕ | 0 < α ∧ ∀ v ∈ cycleSubgroup (∏ i, q i) n,
        (map^[α]) v = shiftZPow β v} α₀ ∧
      ∀ α, 0 < α → ((∀ v ∈ cycleSubgroup (∏ i, q i) n, (map^[α]) v = shiftZPow β v) ↔
        ∀ i, α ∈ Aset (q i) n β) := by
  classical
  obtain ⟨α, hα⟩ := h
  have hiff : ∀ α, (∀ v ∈ cycleSubgroup (∏ i, q i) n, (map^[α]) v = shiftZPow β v) ↔
      ∀ i, α ∈ Aset (q i) n β := fun α => prop_crit_main q hq α β
  -- a positive solution: α + product of the periods
  let T : ℕ := ∏ i, per (gen (q i) n)
  have hT : 0 < T := Finset.prod_pos fun i _ => per_pos _
  have hpos : α + T ∈ {α : ℕ | 0 < α ∧ ∀ v ∈ cycleSubgroup (∏ i, q i) n,
      (map^[α]) v = shiftZPow β v} := by
    refine ⟨by omega, (hiff _).mpr fun i => ?_⟩
    have hA := (hiff α).mp hα i
    rw [Aset_class (q i) n β hA]
    have : per (gen (q i) n) ∣ T := Finset.dvd_prod_of_mem (fun i => per (gen (q i) n))
      (Finset.mem_univ i)
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using this) |>.symm
  refine ⟨Nat.find ⟨_, hpos⟩, ⟨Nat.find_spec ⟨_, hpos⟩, fun b hb => Nat.find_min' ⟨_, hpos⟩ hb⟩,
    fun α _ => hiff α⟩

end Crit

end DucciI
