module
public import Mathlib.RingTheory.Frobenius

/-!
# Reduction of arithmetic Frobenius multipliers on radicals


## Results and constructions

* `DucciFrob.iterate`
* `DucciFrob.multiplier`
* `DucciFrob.ratio`
-/

@[expose] public section
namespace DucciFrob
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {φ : S →ₐ[R] S} {Q : Ideal S} (h : φ.IsArithFrobAt Q)

include h in
theorem iterate (f : ℕ) (x : S) :
    Ideal.Quotient.mk Q (φ^[f] x) = (Ideal.Quotient.mk Q x) ^ (Nat.card (R ⧸ Q.under R) ^ f) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply', h.mk_apply, ih, pow_succ, pow_mul]

include h in
theorem multiplier {m t f : ℕ} (ht : Nat.card (R ⧸ Q.under R) ^ f = m*t + 1)
    {x ζ : S} (hx : x^m = 1+ζ) :
    Ideal.Quotient.mk Q (φ^[f] x) = (1 + Ideal.Quotient.mk Q ζ)^t * Ideal.Quotient.mk Q x := by
  rw [iterate h, ht, pow_succ, pow_mul, ← map_pow, hx, map_add, map_one]

attribute [local instance] Ideal.Quotient.field
include h in
theorem ratio [Q.IsMaximal] {m t f : ℕ} (ht : Nat.card (R ⧸ Q.under R) ^ f = m*t + 1)
    {x ζ : S} (hx : x^m = 1+ζ) (hn : Ideal.Quotient.mk Q x ≠ 0) :
    Ideal.Quotient.mk Q (φ^[f] x) / Ideal.Quotient.mk Q x =
      (1 + Ideal.Quotient.mk Q ζ)^t := by
  rw [div_eq_iff hn, multiplier h ht hx]

end DucciFrob
