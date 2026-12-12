module
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.Abel

/-!
# Lifting congruences for additive endomorphisms near the identity


## Results and constructions

* `DucciAddLift.iterate_near`
* `DucciAddLift.step`
* `DucciAddLift.lift`
* `DucciAddLift.identity`
-/

@[expose] public section
namespace DucciAddLift

variable {G : Type*} [AddCommGroup G]

def Near (f : AddMonoid.End G) (d : ℕ) := ∀ x, ∃ y, f x - x = d • y

theorem iterate_near {f : AddMonoid.End G} {d : ℕ} (h : Near f d) (k : ℕ) : Near (f ^ k) d := by
  intro x
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := h ((f ^ k) x)
    refine ⟨z + y, ?_⟩
    rw [smul_add, ← hz, ← hy, sub_add_sub_cancel, pow_succ']
    rfl

theorem step {f : AddMonoid.End G} {p d : ℕ} (hp : Near f p) (hd : Near f d) :
    Near (f ^ p) (d * p) := by
  intro x
  obtain ⟨y, hy⟩ := hd x
  have aux (k : ℕ) : ∃ z, (f ^ k) x - x = k • (d • y) + (d*p) • z := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw⟩ := iterate_near hp k y
      have eq := congrArg (f ^ k) hy
      rw [map_sub, map_nsmul, show (f ^ k) y = p • w + y from sub_eq_iff_eq_add.mp hw,
        smul_add, ← mul_smul] at eq
      refine ⟨z + w, ?_⟩
      rw [pow_succ, show (f ^ k * f) x = (f ^ k) (f x) from rfl,
        ← sub_add_sub_cancel ((f ^ k) (f x)) ((f ^ k) x) x,
        eq, hz, add_smul, one_smul, smul_add]
      abel
  obtain ⟨z, hz⟩ := aux p
  refine ⟨y + z, ?_⟩
  rw [hz, ← mul_smul, Nat.mul_comm p d, smul_add]

theorem lift {f : AddMonoid.End G} {p : ℕ} (h : Near f p) (k : ℕ) :
    Near (f ^ (p ^ k)) (p ^ (k+1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ p k, pow_mul, pow_succ p (k+1)]
    exact step (iterate_near h _) ih

theorem identity {f : AddMonoid.End G} {p : ℕ} (h : Near f p) (k : ℕ)
    (hz : ∀ x : G, (p ^ (k+1)) • x = 0) : f ^ (p ^ k) = 1 := by
  ext x
  obtain ⟨y, hy⟩ := lift h k x
  exact sub_eq_zero.mp (hy.trans (hz y))

end DucciAddLift
