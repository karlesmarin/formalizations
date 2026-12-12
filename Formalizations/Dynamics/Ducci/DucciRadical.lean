module
public import Formalizations.Dynamics.Ducci.DucciRecombine
public import Formalizations.Dynamics.Ducci.DucciCRT
public import Formalizations.Dynamics.Ducci.DucciReturn

/-!
# Invariance of shift classes and effective order under radical reduction


## Results and constructions

* `DucciRadical.lift_rel`
* `DucciRadical.realized`
* `DucciRadical.effective_order`
* `DucciRadical.closure_class`
-/

@[expose] public section
noncomputable section
namespace DucciRadical
open Papers.arxiv_2502_03345 DucciFitting DucciStride DucciReversal DucciRadPrep

variable {m n a b : ℕ} [NeZero m] [NeZero n]

theorem lift_rel (h : Rel (rad m) n a b) :
    ∃ E > 0, Rel m n (E*a) b := by
  obtain ⟨E, hE, hdiv, hb⟩ := DucciCRT.exists_exponent m n b (NeZero.pos m) (NeZero.pos n)
    (level m n) (fun _ hp hl _ => ram h hp hl)
  have he : Rel m n (E*a) (E*b) := by
    apply DucciRecombine.combine
    intro p hp inst
    exact primary h hp (hdiv p hp)
  refine ⟨E, hE, fun x => ?_⟩
  rw [he x, ← shiftZPow_ofNat, ← shiftZPow_ofNat]
  exact shiftZPow_eq_of_modEq (Int.natCast_modEq_iff.mpr hb) _

def B (m n : ℕ) [NeZero m] : Set (Fin n) :=
  {b | ∃ a > 0, Rel m n a b.val}

def closure (m n : ℕ) [NeZero m] : ℕ :=
  if (B m n).ncard = n then 2 else if 1 < (B m n).ncard then 1 else 0

theorem realized : B m n = B (rad m) n := by
  ext j
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, DucciReduce.down (q := rad m) (Nat.prod_primeFactors_dvd m) h⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨E, hE, h'⟩ := lift_rel h
    exact ⟨_, Nat.mul_pos hE ht, h'⟩

theorem effective_order : orderOf (H m n) = orderOf (H (rad m) n) := by
  apply eq_of_forall_dvd
  intro j
  have one (q : ℕ) [NeZero q] : orderOf (H q n) ∣ j ↔ Rel q n 0 j := by
    rw [orderOf_dvd_iff_pow_eq_one, DucciReturn.rel_iff, pow_zero, eq_comm]
  rw [one, one]
  constructor
  · exact DucciReduce.down (q := rad m) (Nat.prod_primeFactors_dvd m)
  · intro h
    obtain ⟨E, _, h'⟩ := lift_rel h
    simpa using h'

theorem closure_class : closure m n = closure (rad m) n := by
  unfold closure
  rw [realized]

end DucciRadical
