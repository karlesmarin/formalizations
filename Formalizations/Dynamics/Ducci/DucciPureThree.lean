module
public import Formalizations.Dynamics.Ducci.DucciActions
public import Formalizations.Dynamics.Ducci.DucciRadical
public import Formalizations.Dynamics.Ducci.DucciSixWitness

/-!
# Order and shift classes at length six for powers of three given the first return


## Results and constructions

* `DucciPureThree.order`
* `DucciPureThree.classes`
* `DucciPureThree.card`
-/

@[expose] public section
namespace DucciPureThree
open Papers.arxiv_2502_03345 DucciReversal DucciReturn DucciRadical
variable {l : ℕ}

theorem order (hl : 0 < l) : orderOf (H (3 ^ l) 6) = 3 := by
  have hd : orderOf (H (3 ^ l) 6) ∣ 3 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    ext x : 1
    exact Subtype.ext ((H_pow x 3).trans (DucciSixStable.third x))
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · have : Fact (1 < (3 : ℕ) ^ l) := ⟨one_lt_pow₀ (by decide : (1 : ℕ) < 3) hl.ne'⟩
    let x : cycleSubgroup (3 ^ l) 6 :=
      ⟨_, DucciSixWitness.B_mem ((by decide : Nat.Coprime 2 3).pow_right l)⟩
    have hx : shift^[1] x.val = x.val := by
      rw [← H_pow, pow_one, orderOf_eq_one_iff.mp h]
      rfl
    exact (zero_ne_one (show (0 : ZMod (3 ^ l)) = 1 from congrFun hx 0)).elim
  · exact h

theorem classes (hl : 0 < l) (hf : First (3 ^ l) 6 (2 * 3 ^ l) (3 ^ l)) :
    B (3 ^ l) 6 = {0, 3} := by
  let d := D (3 ^ l) 6
  let s := H (3 ^ l) 6
  let S : Set _ := {g | (∃ t : ℕ, 0 < t ∧ d ^ t = g) ∧ (∃ j : ℕ, s ^ j = g)}
  have ho : orderOf s = 3 := order hl
  have hs : S.Subsingleton := by
    apply Set.ncard_le_one_iff_subsingleton.mp
    simp only [First, rel_iff] at hf
    have h := DucciActions.card d s _ _ hf.1 hf.2.1 hf.2.2
    rw [ho, Nat.gcd_eq_left (dvd_pow_self 3 hl.ne')] at h
    exact le_of_eq h
  have hi : 1 ∈ S := ⟨⟨_, orderOf_pos d, pow_orderOf_eq_one d⟩, 0, pow_zero s⟩
  ext j
  have he : j ∈ B (3 ^ l) 6 ↔ s ^ j.val = 1 := by
    constructor
    · rintro ⟨t, ht, h⟩
      exact hs ⟨⟨t, ht, (rel_iff _ _ t _).mp h⟩, j.val, rfl⟩ hi
    · intro h
      exact ⟨_, orderOf_pos d, (rel_iff _ _ _ _).mpr ((pow_orderOf_eq_one d).trans h.symm)⟩
  rw [he, ← orderOf_dvd_iff_pow_eq_one, ho, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

theorem card (hl : 0 < l) (hf : First (3 ^ l) 6 (2 * 3 ^ l) (3 ^ l)) :
    (B (3 ^ l) 6).ncard = 6 / Nat.gcd 6 (3 ^ l) := by
  have hg : Nat.gcd 6 (3 ^ l) = 3 := Nat.gcd_mul_of_coprime_of_dvd
    ((by decide : Nat.Coprime 2 3).pow_right l) (dvd_pow_self 3 hl.ne')
  rw [classes hl hf, Set.ncard_pair (by decide : (0 : Fin 6) ≠ 3), hg]

end DucciPureThree
