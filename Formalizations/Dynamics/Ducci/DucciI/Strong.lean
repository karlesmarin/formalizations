/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.StrongArith

/-!
# Ducci I: strong closure for products of primes congruent to -1

For even `n ≥ 4` and `m = ∏ p_i^(l_i)` with distinct primes `p_i ≡ -1 (mod n)`: if `4 ∣ n`, closure
is strong iff all `p_i` are congruent modulo `2n`; if `n ≡ 2 (mod 4)`, iff all `v₂(p_i - 1)`
coincide; in the strong case the first return to the shift subgroup is at `P/n`, otherwise the
realised powers `D^α = H^β` are those with `β` even and the first return is at `2P/n`, where `P` is
the order of `D` on `K`.

## Main results

* `DucciI.first_return_period`: the shifts realised by a first return are the multiples of a divisor of `n`
* `DucciI.assemble`: assembly of the strong-closure proposition from the local data and a pairwise criterion
* `DucciI.prop_strong`: strong closure criteria and first return on `ℤ_m^n`, `m = ∏ p_i^(l_i)`, `p_i ≡ -1 (mod n)`, `n` even `≥ 4`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section FirstReturn

variable {m n : ℕ} [NeZero m]

/-- If the realised shifts are the multiples of `d ∣ n` and `H` has order `n` on `K`, then
`P = a (n / d)` for the first return `a`. -/
theorem first_return_period (_hn : 0 < n) {d : ℕ} (hd : d ∣ n) (hd0 : 0 < d)
    (hreal : ∀ β : ℤ, (∃ α, 0 < α ∧ Rel m n α β) ↔ (d : ℤ) ∣ β)
    (hord : ∀ j : ℤ, Rel m n 0 j ↔ (n : ℤ) ∣ j) {a : ℕ} (ha : IsLeast (retSet m n) a) :
    maxPer m n = a * (n / d) := by
  obtain ⟨k, hk⟩ := hd
  have hk' : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd0]
  rw [hk']
  have hapos : 0 < a := ha.1.1
  obtain ⟨βa, hβa⟩ := ha.1.2
  obtain ⟨c, hc⟩ := (hreal βa).mp ⟨a, hapos, hβa⟩
  have h1 : maxPer m n ∣ a * k := by
    have r1 := rel_mul hβa k
    have r2 : Rel m n 0 ((k : ℤ) * βa) := (hord _).mpr ⟨c, by rw [hc, hk]; push_cast; ring⟩
    have r3 := rel_add r1 (rel_zero_zmul r2 (-1))
    rw [add_zero, show (k : ℤ) * βa + -1 * ((k : ℤ) * βa) = 0 by ring, rel_zero_iff,
      mul_comm] at r3
    exact r3
  obtain ⟨j, hj⟩ := first_dvd_maxPer ha
  have r4 : Rel m n (j * a) 0 := by
    have := rel_maxPer (m := m) (n := n); rwa [hj, mul_comm] at this
  have h3 : (n : ℤ) ∣ (j : ℤ) * βa := by
    have := rel_shift_eq (rel_mul hβa j) r4
    rw [sub_zero] at this
    exact (hord _).mp this
  obtain ⟨α', hα'pos, hα'⟩ := (hreal d).mpr dvd_rfl
  obtain ⟨i, hi⟩ := first_dvd ha hα'
  have h4 : (n : ℤ) ∣ (i : ℤ) * βa - d := by
    rw [hi, mul_comm] at hα'
    exact (hord _).mp (rel_shift_eq (rel_mul hβa i) hα')
  have h5 : (n : ℤ) ∣ (j : ℤ) * d := by
    have e : (j : ℤ) * d = (i : ℤ) * ((j : ℤ) * βa) - (j : ℤ) * ((i : ℤ) * βa - d) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_right h4 _)
  have h6 : k ∣ j := by
    have h5' : d * k ∣ j * d := by rw [← hk]; exact_mod_cast h5
    rw [mul_comm j] at h5'
    exact Nat.dvd_of_mul_dvd_mul_left hd0 h5'
  have h7 : j ∣ k := by
    rw [hj] at h1; exact Nat.dvd_of_mul_dvd_mul_left hapos h1
  rw [hj, Nat.dvd_antisymm h7 h6]

end FirstReturn

section Assemble

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem forall_or_right {C : ι → ι → Prop} {Q : Prop} :
    (∀ i j, C i j ∨ Q) ↔ (∀ i j, C i j) ∨ Q := by
  constructor
  · intro h
    by_cases hQ : Q
    · exact Or.inr hQ
    · exact Or.inl fun i j => (h i j).resolve_right hQ
  · rintro (h | h) i j
    · exact Or.inl (h i j)
    · exact Or.inr h

/-- Assembly of `prop:strong` from the local data and a pairwise criterion `C`. -/
theorem assemble [Nonempty ι] (hn4 : 4 ≤ n) (hn : Even n) (q : ι → ℕ) [∀ i, NeZero (q i)]
    [NeZero (∏ i, q i)] (hcop : Pairwise (Function.onFun Nat.Coprime q)) (t g : ι → ℕ)
    (hrel : ∀ i, Rel (q i) n (t i) 1) (hP : ∀ i, maxPer (q i) n = n * g i)
    (hord : ∀ i, ∀ j : ℤ, Rel (q i) n 0 j ↔ (n : ℤ) ∣ j) (C : ι → ι → Prop)
    (hpair : ∀ i j (b : ℕ), t i * b ≡ t j * b [MOD Nat.gcd (n * g i) (n * g j)] ↔ C i j ∨ 2 ∣ b) :
    (IsHClosed (∏ i, q i) n ↔ ∀ i j, C i j) ∧
    (IsHClosed (∏ i, q i) n → IsLeast (retSet (∏ i, q i) n) (maxPer (∏ i, q i) n / n)) ∧
    (¬ IsHClosed (∏ i, q i) n →
      (∀ β : ℤ, (∃ α, 0 < α ∧ Rel (∏ i, q i) n α β) ↔ 2 ∣ β) ∧
      IsLeast (retSet (∏ i, q i) n) (2 * maxPer (∏ i, q i) n / n)) := by
  have hn0 : 0 < n := by omega
  have hglob : ∀ α β, Rel (∏ i, q i) n α β ↔ ∀ i, Rel (q i) n α β := by
    intro α β
    rw [Rel, prop_crit_main q hcop α β]
    exact forall_congr' fun i => (lem_basic (q i) n).2 α β
  have hloc : ∀ i (α b : ℕ), Rel (q i) n α b ↔ α ≡ t i * b [MOD n * g i] := by
    intro i α b
    have h0 : Rel (q i) n (t i * b) b := by
      have := rel_mul (hrel i) b
      rwa [mul_one, mul_comm] at this
    rw [← hP i]
    exact rel_iff_modEq h0 α
  have hrealN : ∀ b : ℕ, (∃ α, 0 < α ∧ Rel (∏ i, q i) n α b) ↔ (∀ i j, C i j) ∨ 2 ∣ b := by
    intro b
    rw [← forall_or_right]
    have hpw : (∀ i j, C i j ∨ 2 ∣ b) ↔
        ∀ i j, t i * b ≡ t j * b [MOD Nat.gcd (n * g i) (n * g j)] :=
      forall_congr' fun i => forall_congr' fun j => (hpair i j b).symm
    rw [hpw]
    constructor
    · rintro ⟨α, -, hα⟩ i j
      have hi := (hloc i α b).mp ((hglob α b).mp hα i)
      have hj := (hloc j α b).mp ((hglob α b).mp hα j)
      exact (Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) hi).symm.trans
        (Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) hj)
    · intro h
      have hpos : ∀ i ∈ (Finset.univ : Finset ι), 0 < n * g i := by
        intro i _
        rw [← hP i]; exact maxPer_pos _ _
      obtain ⟨x, hx⟩ := gen_crt Finset.univ (fun i => n * g i) (fun i => t i * b) hpos
        (fun i _ j _ => h i j)
      set T := ∏ i, (n * g i) with hT
      have hTpos : 0 < T := Finset.prod_pos hpos
      refine ⟨x + T, by omega, (hglob _ _).mpr fun i => (hloc i _ b).mpr ?_⟩
      have hdvd : n * g i ∣ T := Finset.dvd_prod_of_mem (fun i => n * g i) (Finset.mem_univ i)
      have h0 : T ≡ 0 [MOD n * g i] := Nat.modEq_zero_iff_dvd.mpr hdvd
      simpa using (hx i (Finset.mem_univ i)).add h0
  -- integer shifts
  have hreduce : ∀ β : ℤ, ∃ b : ℕ, (b : ℤ) ≡ β [ZMOD n] ∧ ((2 : ℤ) ∣ β ↔ 2 ∣ b) := by
    intro β
    refine ⟨(β % n).toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg β (by omega))]; exact Int.mod_modEq β n
    · have hb : (((β % n).toNat : ℕ) : ℤ) = β % n := Int.toNat_of_nonneg (Int.emod_nonneg β (by omega))
      have h2n : (2 : ℤ) ∣ n := by exact_mod_cast even_iff_two_dvd.mp hn
      rw [← Int.natCast_dvd_natCast, hb, Nat.cast_ofNat, Int.emod_def]
      exact (dvd_sub_left (dvd_mul_of_dvd_left h2n _)).symm
  have hrealZ : ∀ β : ℤ, (∃ α, 0 < α ∧ Rel (∏ i, q i) n α β) ↔ (∀ i j, C i j) ∨ 2 ∣ β := by
    intro β
    obtain ⟨b, hb, h2⟩ := hreduce β
    rw [h2, ← hrealN b]
    constructor
    · rintro ⟨α, hα, h⟩; exact ⟨α, hα, rel_congr hb.symm h⟩
    · rintro ⟨α, hα, h⟩; exact ⟨α, hα, rel_congr hb h⟩
  have hstrong : IsHClosed (∏ i, q i) n ↔ ∀ i j, C i j := by
    rw [isHClosed_iff_relation]
    have := hrealZ 1
    simp only [show ¬ (2 : ℤ) ∣ 1 by norm_num, or_false] at this
    rw [← this]
    constructor
    · rintro ⟨α, hα, h⟩; exact ⟨α, hα, fun v hv => by rw [h v hv, shiftZPow_one]⟩
    · rintro ⟨α, hα, h⟩; exact ⟨α, hα, fun v hv => by rw [h v hv, shiftZPow_one]⟩
  have hordG : ∀ j : ℤ, Rel (∏ i, q i) n 0 j ↔ (n : ℤ) ∣ j := by
    intro j
    obtain ⟨i0⟩ := ‹Nonempty ι›
    constructor
    · intro h; exact (hord i0 j).mp ((hglob 0 j).mp h i0)
    · rintro ⟨k, rfl⟩; exact rel_zero_n_mul _ k
  obtain ⟨a, ha⟩ := exists_first (∏ i, q i) n
  refine ⟨hstrong, ?_, ?_⟩
  · intro hs
    have hreal1 : ∀ β : ℤ, (∃ α, 0 < α ∧ Rel (∏ i, q i) n α β) ↔ ((1 : ℕ) : ℤ) ∣ β := by
      intro β; rw [hrealZ]; simp [hstrong.mp hs]
    have hP := first_return_period hn0 (one_dvd n) one_pos hreal1 hordG ha
    rw [Nat.div_one] at hP
    rw [hP, Nat.mul_div_cancel _ hn0]; exact ha
  · intro hs
    have hreal2 : ∀ β : ℤ, (∃ α, 0 < α ∧ Rel (∏ i, q i) n α β) ↔ ((2 : ℕ) : ℤ) ∣ β := by
      intro β; rw [hrealZ, ← hstrong]; simp [hs]
    refine ⟨fun β => by rw [hreal2]; norm_cast, ?_⟩
    have hP := first_return_period hn0 (even_iff_two_dvd.mp hn) two_pos hreal2 hordG ha
    obtain ⟨r, hr⟩ := hn
    have hr' : n / 2 = r := by omega
    rw [hP, hr', show 2 * (a * r) = a * n by rw [hr]; ring, Nat.mul_div_cancel _ hn0]
    exact ha

end Assemble

/-- `prop:strong`. Let `n ≥ 4` be even and `m = ∏ p_i^(l_i)` with distinct primes
`p_i ≡ -1 (mod n)` and `l_i ≥ 1`; let `P` be the order of `D` on `K(ℤ_m^n)`.
(1) If `4 ∣ n`, closure is strong iff all `p_i` are congruent modulo `2n`.
(2) If `n ≡ 2 (mod 4)`, closure is strong iff all `v₂(p_i - 1)` coincide.
(3) In the strong case the first return to `⟨H⟩` happens at `P/n`.
(4) Otherwise the realised powers `D^α = H^β` (`α > 0`) are exactly those with `β` even, and the
first return happens at `2P/n`. -/
theorem prop_strong {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    (hn : Even n) (hn4 : 4 ≤ n) (p l : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hmod : ∀ i, (p i : ℤ) ≡ -1 [ZMOD n]) (hl : ∀ i, 1 ≤ l i)
    [∀ i, NeZero (p i ^ l i)] [NeZero (∏ i, p i ^ l i)] :
    (4 ∣ n → (IsHClosed (∏ i, p i ^ l i) n ↔ ∀ i j, p i ≡ p j [MOD 2 * n])) ∧
    (n % 4 = 2 → (IsHClosed (∏ i, p i ^ l i) n ↔
      ∀ i j, padicValNat 2 (p i - 1) = padicValNat 2 (p j - 1))) ∧
    (IsHClosed (∏ i, p i ^ l i) n →
      IsLeast (retSet (∏ i, p i ^ l i) n) (maxPer (∏ i, p i ^ l i) n / n)) ∧
    (¬ IsHClosed (∏ i, p i ^ l i) n →
      (∀ β : ℤ, (∃ α, 0 < α ∧ Rel (∏ i, p i ^ l i) n α β) ↔ 2 ∣ β) ∧
      IsLeast (retSet (∏ i, p i ^ l i) n) (2 * maxPer (∏ i, p i ^ l i) n / n)) := by
  have hNZ : ∀ i, NeZero (p i) := fun i => ⟨(hp i).ne_zero⟩
  choose t g hrel hP hgt hodd hcong h2g h2m _hv1 hu using
    fun i => @local_data n (p i) (l i) (hNZ i) hn hn4 (hp i) (hmod i) (hl i)
  have hord : ∀ i, ∀ j : ℤ, Rel (p i ^ l i) n 0 j ↔ (n : ℤ) ∣ j := fun i =>
    @shift_order n (p i) (l i) (hNZ i) hn (by omega) (hp i) (prime_not_dvd (hp i) (hmod i)) (hl i)
  have hcop : Pairwise (Function.onFun Nat.Coprime fun i => p i ^ l i) := by
    intro i j hij
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij))
  have key := fun C hC => assemble hn4 hn (fun i => p i ^ l i) hcop t g hrel hP hord C hC
  have hg0 : ∀ i, 0 < g i := by
    intro i
    have := maxPer_pos (p i ^ l i) n
    rw [hP i] at this
    exact Nat.pos_of_mul_pos_left this
  have pair4 : 4 ∣ n → ∀ i j (b : ℕ), t i * b ≡ t j * b [MOD Nat.gcd (n * g i) (n * g j)] ↔
      p i ≡ p j [MOD 2 * n] ∨ 2 ∣ b := by
    intro h4 i j b
    have hv : ∀ k, padicValNat 2 (p k - 1) = 1 := fun k => v2_eq_one (hp k) (hmod k) h4
    have h2 : ∀ k, 2 ∣ g k := fun k => by have := h2g k; rwa [hv k, pow_one] at this
    exact pair_four h4 (h2 i) (h2 j) (fun w hw => by have := h2m i w hw; rwa [hv i] at this) (hodd i) (hgt i) (hgt j)
      (hcong i) (hcong j) (n_dvd_succ (hmod i)) (n_dvd_succ (hmod j))
  have pair2 : n % 4 = 2 → ∀ i j (b : ℕ), t i * b ≡ t j * b [MOD Nat.gcd (n * g i) (n * g j)] ↔
      padicValNat 2 (p i - 1) = padicValNat 2 (p j - 1) ∨ 2 ∣ b := by
    intro h2 i j b
    exact pair_two h2 (hg0 i) (h2g i) (h2g j) (h2m i) (h2m j) (hodd i) (hgt i) (hgt j)
      (n_dvd_t_sub (hcong i) (hcong j) (hmod i) (hmod j)) (hu i) (hu j)
  have h42 : 4 ∣ n ∨ n % 4 = 2 := by obtain ⟨r, hr⟩ := hn; omega
  refine ⟨fun h4 => (key _ (pair4 h4)).1, fun h2 => (key _ (pair2 h2)).1, ?_, ?_⟩
  · rcases h42 with h | h
    · exact (key _ (pair4 h)).2.1
    · exact (key _ (pair2 h)).2.1
  · rcases h42 with h | h
    · exact (key _ (pair4 h)).2.2
    · exact (key _ (pair2 h)).2.2

end DucciI
