module
public import Formalizations.Dynamics.Ducci.DucciDensity
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Natural densities among primes, finite exceptions and differences of sets


## Results and constructions

* `DucciPrimeDensity.grows`
* `DucciPrimeDensity.all`
* `DucciPrimeDensity.Has.congr`
* `DucciPrimeDensity.Has.diff`
* `DucciPrimeDensity.Has.compl`
* `DucciPrimeDensity.none`
* `DucciPrimeDensity.truncation`
-/

@[expose] public section
noncomputable section
namespace DucciPrimeDensity
open Filter
open scoped Topology Classical

def count (P : ℕ → Prop) (N : ℕ) := Nat.count (fun p => p.Prime ∧ P p) N
def freq (P : ℕ → Prop) (X : ℕ) : ℝ := (count P (X+1) : ℝ) / Nat.primeCounting X
def Has (P : ℕ → Prop) (d : ℝ) := Tendsto (freq P) atTop (𝓝 d)

theorem grows : Tendsto (fun X => (Nat.primeCounting X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting

theorem all : Has (fun _ => True) 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with X hx
  have he : count (fun _ => True) (X+1) = Nat.primeCounting X := by
    unfold count Nat.primeCounting Nat.primeCounting'
    simp
  rw [freq, he, div_self (by positivity)]

variable {P Q : ℕ → Prop} {d e : ℝ}

theorem Has.congr (h : Has P d) (N : ℕ)
    (he : ∀ p ≥ N, Nat.Prime p → (P p ↔ Q p)) : Has Q d := by
  let c : ℝ := (count Q N : ℝ) - count P N
  have aux (n : ℕ) (hn : N ≤ n) : (count Q n : ℝ) = count P n + c := by
    induction n, hn using Nat.le_induction with
    | base => unfold c; ring
    | succ n hn ih =>
      have hh : (n.Prime ∧ P n) ↔ (n.Prime ∧ Q n) := and_congr_right (he n hn)
      unfold count at *
      simp only [Nat.count_succ, Nat.cast_add, ih, hh]
      ring
  have hc : Tendsto (fun X => c / (Nat.primeCounting X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grows
  unfold Has at *
  apply ((show d + 0 = d by simp) ▸ h.add hc : Tendsto (fun X => freq P X + c / (Nat.primeCounting X : ℝ)) atTop (𝓝 d)).congr'
  filter_upwards [eventually_ge_atTop N] with X hx
  rw [freq, freq, aux (X+1) (by omega), add_div]

theorem Has.diff (h : Has P d) (g : Has Q e) (hsub : ∀ p, Q p → P p) :
    Has (fun p => P p ∧ ¬ Q p) (d-e) := by
  have aux (n : ℕ) : count (fun p => P p ∧ ¬ Q p) n + count Q n = count P n := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      have := hsub n
      unfold count at *
      simp only [Nat.count_succ]
      rw [← ih, Nat.add_add_add_comm]
      congr 1
      split_ifs <;> first | omega | tauto
  unfold Has at *
  apply (h.sub g).congr'
  filter_upwards with X
  simp only [freq, ← sub_div, ← aux (X+1), Nat.cast_add, add_sub_cancel_right]
theorem Has.compl (h : Has P d) : Has (fun p => ¬ P p) (1-d) := by
  apply (all.diff h (fun _ _ => trivial)).congr 0
  simp

theorem none : Has (fun _ => False) 0 := by
  simpa using all.compl

theorem truncation (P : ℕ → Prop) (Q : ℕ → ℕ → Prop) (δ b : ℕ → ℝ)
    (err : ℕ → ℕ → ℝ) (hg : ∀ k, Has (Q k) (δ k))
    (he : ∀ k, Tendsto (err k) atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ k, ∀ᶠ X in atTop, 0 ≤ freq P X - freq (Q k) X ∧
      freq P X - freq (Q k) X ≤ b k + err k X) :
    ∃ L, Has P L ∧ ∀ k, 0 ≤ L - δ k ∧ L - δ k ≤ b k :=
  DucciDensity.limit_eventually _ _ _ _ _ hg he hb h
end DucciPrimeDensity
