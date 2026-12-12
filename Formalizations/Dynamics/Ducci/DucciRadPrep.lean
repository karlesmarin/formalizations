module
public import Formalizations.Dynamics.Ducci.DucciRamified
public import Formalizations.Dynamics.Ducci.DucciLocalLift
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Ramification and lifting on the primary components of the modulus


## Results and constructions

* `DucciRadPrep.active_iff`
* `DucciRadPrep.ram`
* `DucciRadPrep.primary`
-/

@[expose] public section
noncomputable section
namespace DucciRadPrep
open Papers.arxiv_2502_03345 DucciFitting DucciStride
open scoped Classical

def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p

instance (m : ℕ) : NeZero (rad m) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero⟩

def Active (p n : ℕ) : Prop :=
  ∃ x : X p n, x ≠ 0 ∧ ∃ t > 0, map^[t] x = x

def level (m n p : ℕ) := if Active p n then m.factorization p - 1 else 0

variable {m n p a b : ℕ} [NeZero m] [NeZero n]

omit [NeZero m] [NeZero n] in
theorem active_iff [NeZero p] :
    Active p n ↔ ∃ x : cycleSubgroup p n, x.val ≠ 0 := by
  constructor
  · rintro ⟨x, hx, ht⟩
    exact ⟨⟨x, (mem_cycleSubgroup_iff_mem_cycle_self _).mpr
      ((mem_cycle_self_iff_exists_pos_iterate_eq _).mpr ht)⟩, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.val, hx, _, maxPer_pos p n,
      (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp x.property⟩

omit [NeZero m] in
theorem ram (h : Rel (rad m) n a b) (hp : p ∈ m.primeFactors)
    (hl : level m n p ≠ 0) : p ^ n.factorization p ∣ b := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have ha : Active p n := by
    by_contra hn
    simp [level, hn] at hl
  have hd : p ∣ rad m := Finset.dvd_prod_of_mem (fun i => i) hp
  have : NeZero (ordCompl[p] n) := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  exact ((DucciRamified.ramification _ (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    (active_iff.mp ha) a b).mp (DucciReduce.down hd h)).2.1

omit [NeZero n] in
theorem primary (h : Rel (rad m) n a b) (hp : p ∈ m.primeFactors)
    {E : ℕ} (hE : p ^ level m n p ∣ E) [NeZero (p^m.factorization p)] :
    Rel (p^m.factorization p) n (E*a) (E*b) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have : NeZero p := ⟨pp.ne_zero⟩
  have hd : p ∣ rad m := Finset.dvd_prod_of_mem (fun i => i) hp
  have hpos := pp.factorization_pos_of_dvd (NeZero.ne m) (Nat.dvd_of_mem_primeFactors hp)
  let k := m.factorization p - 1
  have hk : m.factorization p = k + 1 := by omega
  suffices hh : Rel (p^(k+1)) n (E*a) (E*b) by
    convert hh using 1
    all_goals rw [hk]
  by_cases ha : Active p n
  · have hdv : p^k ∣ E := by simpa [level, ha, k] using hE
    obtain ⟨z, rfl⟩ := hdv
    rw [Nat.mul_comm (p^k) z, Nat.mul_assoc, Nat.mul_assoc]
    exact DucciLocalLift.scale z (DucciLocalLift.lift k (DucciReduce.down hd h))
  · rw [active_iff] at ha
    push Not at ha
    exact DucciLocalLift.trivial_lift k ha

end DucciRadPrep
