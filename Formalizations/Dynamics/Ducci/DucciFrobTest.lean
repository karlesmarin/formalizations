module
public import Formalizations.Dynamics.Ducci.DucciProjected
public import Formalizations.Dynamics.Ducci.DucciFrob

/-!
# Testing a shift in a residue field using roots and radicals


## Results and constructions

* `DucciFrobTest.criterion`
-/

@[expose] public section
namespace DucciFrobTest
open DucciRadical
attribute [local instance] Ideal.Quotient.field

theorem criterion {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {φ : S →ₐ[R] S} {Q : Ideal S} [Q.IsMaximal] (h : φ.IsArithFrobAt Q)
    {p n m t f : ℕ} [Fact p.Prime] [NeZero n] [CharP (S ⧸ Q) p]
    (hp : Nat.Coprime p n) (ht : 0 < t) (hc : Nat.Coprime t n)
    (hf : Nat.card (R ⧸ Q.under R)^f = m*t + 1)
    {z : S} (hz : IsPrimitiveRoot (Ideal.Quotient.mk Q z) n)
    (x : ℕ → S) (hx : ∀ j < n, (x j)^m = 1+z^j) (hm : 0 < m) (b : Fin n) :
    b ∈ B p n ↔ ∃ a : ℕ, 0 < a ∧ ∀ j < n, 1 + (Ideal.Quotient.mk Q z)^j ≠ 0 →
      (Ideal.Quotient.mk Q (φ^[f] (x j)) / Ideal.Quotient.mk Q (x j))^a =
        ((Ideal.Quotient.mk Q z)^j)^(t*b.val) := by
  have he (j : ℕ) (hj : j < n) (hn : 1 + (Ideal.Quotient.mk Q z)^j ≠ 0) :
      Ideal.Quotient.mk Q (φ^[f] (x j)) / Ideal.Quotient.mk Q (x j) =
        (1 + (Ideal.Quotient.mk Q z)^j)^t := by
    have hu : Ideal.Quotient.mk Q (x j) ≠ 0 := by
      intro hh
      have hw := congrArg (Ideal.Quotient.mk Q) (hx j hj)
      rw [map_pow, hh, zero_pow hm.ne', map_add, map_one, map_pow] at hw
      exact hn hw.symm
    rw [DucciFrob.ratio h hf (hx j hj) hu, map_pow]
  rw [DucciProjected.test hz hp ht hc]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro H j hj hn
    rw [he j hj hn]
    exact H _ (by rw [pow_right_comm, hz.pow_eq_one, one_pow]) hn
  · intro H w hw hn
    obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one hw
    rw [← he j hj hn]
    exact H j hj hn
end DucciFrobTest
