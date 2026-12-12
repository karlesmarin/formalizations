module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Joint counting in a finite nilpotent and recurrent decomposition


## Results and constructions

* `DucciTransientComplete.decomposition_iterate`
* `DucciTransientComplete.joint_spectrum_count`
* `DucciTransientComplete.ducci_joint_spectrum`
-/

@[expose] public section

namespace DucciTransientComplete

def ExactTransient {N : Type} [Zero N] (a : N → N) (t : ℕ) (n : N) : Prop :=
  a^[t] n = 0 ∧ ∀ s < t, a^[s] n ≠ 0

def ExactPeriod {K : Type} (p : K → K) (d : ℕ) (k : K) : Prop :=
  Function.minimalPeriod p k = d

noncomputable def Q (N : Type) [Zero N] [Fintype N] (a : N → N) (t : ℕ) : ℕ :=
  Nat.card {n : N // ExactTransient a t n}

noncomputable def C (K : Type) [Fintype K] (p : K → K) (d : ℕ) : ℕ :=
  Nat.card {k : K // ExactPeriod p d k}

def JointSpectrum
    {α N K : Type} [Zero N] (e : α ≃ N × K) (a : N → N) (p : K → K)
    (t d : ℕ) : Type :=
  {x : α // ExactTransient a t (e x).1 ∧ ExactPeriod p d (e x).2}

def jointEquiv
    {α N K : Type} [Zero N] (e : α ≃ N × K) (a : N → N) (p : K → K)
    (t d : ℕ) :
    JointSpectrum e a p t d ≃
      ({n : N // ExactTransient a t n} × {k : K // ExactPeriod p d k}) := by
  let forward : JointSpectrum e a p t d →
      ({n : N // ExactTransient a t n} × {k : K // ExactPeriod p d k}) :=
    fun x =>
      (⟨(e x.1).1, x.2.1⟩, ⟨(e x.1).2, x.2.2⟩)
  let backward :
      ({n : N // ExactTransient a t n} × {k : K // ExactPeriod p d k}) →
        JointSpectrum e a p t d :=
    fun y =>
      ⟨e.symm (y.1.1, y.2.1), by
        simpa [JointSpectrum] using And.intro y.1.2 y.2.2⟩
  exact
    { toFun := forward
      invFun := backward
      left_inv := by
        intro x
        apply Subtype.ext
        change e.symm ((e x.1).1, (e x.1).2) = x.1
        simp
      right_inv := by
        intro y
        apply Prod.ext
        · apply Subtype.ext
          change (e (e.symm (y.1.1, y.2.1))).1 = y.1.1
          simp
        · apply Subtype.ext
          change (e (e.symm (y.1.1, y.2.1))).2 = y.2.1
          simp }

theorem decomposition_iterate
    {α N K : Type} [Zero N]
    (e : α ≃ N × K) (f : α → α) (a : N → N) (p : K → K)
    (hconj : ∀ x, e (f x) = (a (e x).1, p (e x).2))
    (r : ℕ) (x : α) :
    e (f^[r] x) = (a^[r] (e x).1, p^[r] (e x).2) := by
  induction r with
  | zero => simp
  | succ r ihr =>
      rw [Function.iterate_succ_apply', hconj, ihr]
      apply Prod.ext
      · change a (a^[r] (e x).1) = a^[r + 1] (e x).1
        rw [← Function.iterate_succ_apply' a r, Function.iterate_succ_apply a r]
      · change p (p^[r] (e x).2) = p^[r + 1] (e x).2
        rw [← Function.iterate_succ_apply' p r, Function.iterate_succ_apply p r]

theorem joint_spectrum_count
    {α N K : Type} [Zero N] [Fintype α] [Fintype N] [Fintype K]
    (e : α ≃ N × K) (f : α → α) (a : N → N) (p : K → K)
    (_hconj : ∀ x, e (f x) = (a (e x).1, p (e x).2))
    (_hnil : ∃ T : ℕ, ∀ n : N, a^[T] n = 0)
    (_hper : Function.Bijective p) (t d : ℕ) :
    Nat.card (JointSpectrum e a p t d) = Q N a t * C K p d := by
  classical
  let h := jointEquiv e a p t d
  rw [Nat.card_congr h, Nat.card_prod]
  rfl

theorem ducci_joint_spectrum
    {α N K : Type} [Zero N] [Fintype α] [Fintype N] [Fintype K]
    (e : α ≃ N × K) (f : α → α) (a : N → N) (p : K → K)
    (hconj : ∀ x, e (f x) = (a (e x).1, p (e x).2))
    (hnil : ∃ T : ℕ, ∀ n : N, a^[T] n = 0)
    (hper : Function.Bijective p) (t d : ℕ) :
    Nat.card (JointSpectrum e a p t d) = Q N a t * C K p d :=
  joint_spectrum_count e f a p hconj hnil hper t d

end DucciTransientComplete
