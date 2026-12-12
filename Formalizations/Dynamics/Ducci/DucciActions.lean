module
public import Formalizations.Dynamics.Ducci.DucciFirstReturn
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Number of common powers of two finite group elements given a first return


## Results and constructions

* `DucciActions.card`
-/

@[expose] public section
namespace DucciActions

theorem card {G : Type*} [Group G] [Finite G] (D H : G) (a b : ℕ)
    (hab : D ^ a = H ^ b) (ha : 0 < a)
    (hmin : ∀ t j : ℕ, 0 < t → D ^ t = H ^ j → a ≤ t) :
    Nat.card {g : G // (∃ t : ℕ, 0 < t ∧ D ^ t = g) ∧ (∃ j : ℕ, H ^ j = g)} =
      orderOf H / Nat.gcd (orderOf H) b := by
  have hp (x y : G) : y ∈ Subgroup.zpowers x ↔ ∃ k : ℕ, x ^ k = y :=
    mem_powers_iff_mem_zpowers.symm.trans (Submonoid.mem_powers_iff y x)
  obtain ⟨r, hr, hdiv⟩ :=
    DucciFirstReturn.subgroup_first_return D (Subgroup.zpowers H)
  have hra : r ≤ a := Nat.le_of_dvd ha ((hdiv a).mp ((hp H _).mpr ⟨b, hab.symm⟩))
  obtain ⟨j, hj⟩ := (hp H _).mp ((hdiv r).mpr dvd_rfl)
  have he : r = a := le_antisymm hra (hmin r j hr hj.symm)
  subst r
  rw [← orderOf_pow H (n := b), ← Nat.card_zpowers]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  change _ ↔ g ∈ Subgroup.zpowers (H ^ b)
  rw [hp]
  constructor
  · rintro ⟨⟨t, _, rfl⟩, h⟩
    obtain ⟨k, rfl⟩ := (hdiv t).mp ((hp H _).mpr h)
    exact ⟨k, by rw [pow_mul, hab]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨orderOf D + a * k, Nat.add_pos_left (orderOf_pos D) _, ?_⟩,
      b * k, pow_mul H b k⟩
    rw [pow_add, pow_orderOf_eq_one, one_mul, pow_mul, hab]

end DucciActions
