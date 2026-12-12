module
public import Formalizations.Dynamics.Ducci.DucciActions
public import Formalizations.Dynamics.Ducci.DucciRadical

/-!
# Counting shift classes from a first return when the shift has full order


## Results and constructions

* `DucciFullOrder.card`
-/

@[expose] public section
namespace DucciFullOrder
open DucciReversal DucciReturn DucciRadical

theorem card {m n a b : ℕ} [NeZero m] [NeZero n]
    (hf : First m n a b) (ho : orderOf (H m n) = n) :
    (B m n).ncard = n / Nat.gcd n b := by
  let S : Set _ := {g | (∃ t : ℕ, 0 < t ∧ D m n ^ t = g) ∧ (∃ j : ℕ, H m n ^ j = g)}
  have hs : S.ncard = n / Nat.gcd n b := by
    simp only [First, rel_iff] at hf
    have h := DucciActions.card (D m n) (H m n) a b hf.1 hf.2.1 hf.2.2
    rw [ho] at h
    exact h
  refine Eq.trans ?_ hs
  refine Set.ncard_congr (fun j _ => H m n ^ j.val) ?_ ?_ ?_
  · rintro j ⟨t, ht, h⟩
    exact ⟨⟨t, ht, (rel_iff m n t j.val).mp h⟩, j.val, rfl⟩
  · intro i j _ _ h
    rw [pow_eq_pow_iff_modEq, ho] at h
    exact Fin.ext (h.eq_of_lt_of_lt i.isLt j.isLt)
  · rintro g ⟨⟨t, ht, h⟩, j, rfl⟩
    have hj : H m n ^ (j % n) = H m n ^ j := by
      rw [pow_eq_pow_iff_modEq, ho]
      exact Nat.mod_modEq j n
    exact ⟨⟨j % n, Nat.mod_lt j (NeZero.pos n)⟩,
      ⟨t, ht, (rel_iff m n t _).mpr (h.trans hj.symm)⟩, hj⟩
end DucciFullOrder
