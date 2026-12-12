module
public import Formalizations.Dynamics.Ducci.DucciSmallDensity
public import Formalizations.Dynamics.Ducci.DucciSixSize

/-!
# Deducing a four-way distribution from two marginal densities and their intersection


## Results and constructions

* `DucciJointDensity.cases_size`
* `DucciJointDensity.joint`
-/

@[expose] public section
noncomputable section
namespace DucciJointDensity
open DucciPrimeDensity DucciRadical

def size (p : ℕ) := if hp : p = 0 then 0 else
  letI : NeZero p := ⟨hp⟩
  (B p 6).ncard

def event (d p : ℕ) := ¬ p ∣ 6 ∧ d ∣ size p
def exactSize (d p : ℕ) := ¬ p ∣ 6 ∧ size p = d

theorem cases_size {p : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ 6) :
    size p = 1 ∨ size p = 2 ∨ size p = 3 ∨ size p = 6 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc := hp.coprime_iff_not_dvd.mpr h
  have hm : 1 < 2^0*3^0*p := by simpa using hp.one_lt
  obtain ⟨δ, hz, _, hs, _⟩ := DucciSixFirst.first 0 0 p hc
  have he := (DucciSixSize.card 0 0 p hc hm δ hz hs).1
  simp only [pow_zero, one_mul] at he
  have hd : size p ∣ 6 := by
    rw [size, dite_eq_right hp.ne_zero]
    rw [he]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hl := Nat.le_of_dvd (by decide : 0 < 6) hd
  generalize size p = s at *
  interval_cases s <;> omega

theorem joint (h2 : Has (event 2) (65/112)) (h3 : Has (event 3) (7/13))
    (h23 : Has (fun p => event 2 p ∧ event 3 p) (737/1456)) :
    Has (exactSize 1) (141/364) ∧ Has (exactSize 2) (27/364) ∧
    Has (exactSize 3) (47/1456) ∧ Has (exactSize 6) (737/1456) := by
  have a := h2.diff h23 (fun _ h => h.1)
  have b := h3.diff h23 (fun _ h => h.2)
  have c := h2.compl.diff b (by intro p h he; exact h.2 ⟨he,h.1⟩)
  norm_num at a b c
  refine ⟨c.congr 7 ?_, a.congr 7 ?_, b.congr 7 ?_, h23.congr 7 ?_⟩
  all_goals
    intro p hp h
    have hn : ¬ p ∣ 6 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 6) hd; omega
    have := cases_size h hn
    simp only [event, exactSize, hn, not_false_eq_true, true_and]
    omega
end DucciJointDensity
