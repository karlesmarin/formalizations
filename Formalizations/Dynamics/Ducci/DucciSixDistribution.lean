module
public import Formalizations.Dynamics.Ducci.DucciSixValuation
public import Formalizations.Dynamics.Ducci.DucciSixThird
public import Formalizations.Dynamics.Ducci.DucciJointDensity
public import Formalizations.Dynamics.Ducci.DucciSixDensity

/-!
# Reduction of the length-six distribution to three residual-order densities


## Results and constructions

* `DucciSixDistribution.events`
* `DucciSixDistribution.distribution`
-/

@[expose] public section
noncomputable section
namespace DucciSixDistribution
open DucciPrimeDensity DucciJointDensity

def A2 (p : ℕ) :=
  let r := padicValNat 2 (orderOf (2 : ZMod p))
  let s := padicValNat 2 (orderOf (3 : ZMod p))
  (s = 0 ∧ r ≤ 1) ∨ (2 ≤ s ∧ r ≤ s)

def A3 (p : ℕ) := ¬ 3 ∣ orderOf (2 : ZMod p) ∧ ¬ 3 ∣ orderOf (3 : ZMod p)

theorem events (p : ℕ) (hp : 7 ≤ p) (h : Nat.Prime p) :
    (A2 p ↔ event 2 p) ∧ (A3 p ↔ event 3 p) := by
  let : Fact p.Prime := ⟨h⟩
  have hn : ¬ p ∣ 6 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 6) hd; omega
  have hc := h.coprime_iff_not_dvd.mpr hn
  simp only [event, hn, not_false_eq_true, true_and, size, dite_eq_right h.ne_zero]
  exact ⟨(DucciSixValuation.criterion hc).symm, (DucciSixThird.prime hc).symm⟩

def alpha : ℝ := ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 3) * DucciSixDensity.A2 r
def beta : ℝ := ∑' r : ℕ, (2 / 3 ^ (r + 1) : ℝ) * (1 / 3) ^ (2 * (r + 1))

theorem distribution (h2 : Has A2 ((1+alpha)/2)) (h3 : Has A3 ((1+beta)/2))
    (h23 : Has (fun p => A2 p ∧ A3 p) ((1+alpha*beta)/2)) :
    Has (exactSize 1) (141/364) ∧ Has (exactSize 2) (27/364) ∧
    Has (exactSize 3) (47/1456) ∧ Has (exactSize 6) (737/1456) := by
  have ha : alpha = 9/56 := DucciSixDensity.series.1
  have hb : beta = 1/13 := DucciSixDensity.series.2
  norm_num [ha,hb] at h2 h3 h23
  exact joint (h2.congr 7 fun p hp h => (events p hp h).1)
    (h3.congr 7 fun p hp h => (events p hp h).2)
    (h23.congr 7 fun p hp h => and_congr (events p hp h).1 (events p hp h).2)

end DucciSixDistribution
