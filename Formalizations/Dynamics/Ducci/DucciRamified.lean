module
public import Formalizations.Dynamics.Ducci.DucciPrimeDescent
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Frobenius identities and ramification on the nonzero periodic part


## Results and constructions

* `DucciRamified.frobenius`
* `DucciRamified.ramification`
-/

@[expose] public section
namespace DucciRamified
open Papers.arxiv_2502_03345 DucciFitting DucciStride

variable {p n : ℕ} [Fact p.Prime]

theorem frobenius (x : X p n) : map^[p] x = x + shift^[p] x := by
  let S : AddMonoid.End (X p n) := shiftAddMonoidHom
  have hp : (p : AddMonoid.End (X p n)) = 0 := by
    ext y i
    change (p • y : X p n) i = 0
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h := (Commute.one_left S).add_pow_prime_eq' (Fact.out : p.Prime)
  rw [hp, zero_mul, add_zero, one_pow] at h
  have ev (f : AddMonoid.End (X p n)) (k : ℕ) : (f ^ k) x = f^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg f ih
  have e := DFunLike.congr_fun h x
  change ((1 + S) ^ p) x = x + (S ^ p) x at e
  rw [ev, ev] at e
  exact e

theorem ramification {r : ℕ} [NeZero r] (k : ℕ) (hn : n = p^k * r)
    (hx : ∃ x : cycleSubgroup p n, x.val ≠ 0) (a b : ℕ) :
    Rel p n a b ↔ p^k ∣ a ∧ p^k ∣ b ∧ Rel p r (a / p^k) (b / p^k) :=
  DucciPrimeDescent.ramification (fun {_} _ x => frobenius x) k hn hx a b

end DucciRamified
