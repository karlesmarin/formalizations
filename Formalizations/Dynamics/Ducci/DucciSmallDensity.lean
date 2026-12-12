module
public import Formalizations.Dynamics.Ducci.DucciLengthThree
public import Formalizations.Dynamics.Ducci.DucciFour
public import Formalizations.Dynamics.Ducci.DucciPrimeDensity

/-!
# Reduction of length-three and length-four densities to multiplicative-order laws


## Results and constructions

* `DucciSmallDensity.three`
* `DucciSmallDensity.four`
-/

@[expose] public section
noncomputable section
namespace DucciSmallDensity
open DucciPrimeDensity DucciRadical

def divides (d p : ℕ) := d ∣ orderOf (2 : ZMod p)
def classAt (n c p : ℕ) := ∃ _ : NeZero p, ¬ p ∣ 2*n ∧ DucciRadical.closure p n = c
def triple (n : ℕ) (s w a : ℝ) :=
  Has (classAt n 2) s ∧ Has (classAt n 1) w ∧ Has (classAt n 0) a

theorem three (h3 : Has (divides 3) (3/8)) : triple 3 (5/8) 0 (3/8) := by
  have hc := h3.compl
  rw [show (1:ℝ)-3/8 = 5/8 by norm_num] at hc
  refine ⟨hc.congr 7 ?_, DucciPrimeDensity.none.congr 7 ?_, h3.congr 7 ?_⟩
  all_goals
    intro p hp h
    have : Fact p.Prime := ⟨h⟩
    have hn : ¬ p ∣ 6 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 6) hd; omega
    simp only [classAt, show 2*3=6 from rfl, hn, not_false_eq_true, true_and,
      DucciRadical.closure, DucciLengthThree.card hn, divides]
    simp only [exists_const_iff, nonempty_prop, show NeZero p from inferInstance, true_and]
    split_ifs <;> simp_all

theorem four (h4 : Has (divides 4) (5/12)) (h8 : Has (divides 8) (1/12)) :
    triple 4 (7/12) (1/12) (1/3) := by
  have hc := h4.compl
  have ha := h4.diff h8 (fun _ hd => dvd_trans (by decide : 4 ∣ 8) hd)
  rw [show (1:ℝ)-5/12 = 7/12 by norm_num] at hc
  rw [show (5:ℝ)/12-1/12 = 1/3 by norm_num] at ha
  refine ⟨hc.congr 9 ?_, h8.congr 9 ?_, ha.congr 9 ?_⟩
  all_goals
    intro p hp h
    have : Fact p.Prime := ⟨h⟩
    have hn : ¬ p ∣ 8 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 8) hd; omega
    simp only [classAt, show 2*4=8 from rfl, hn, not_false_eq_true, true_and,
      DucciRadical.closure, DucciFour.card hn, divides]
    simp only [exists_const_iff, nonempty_prop, show NeZero p from inferInstance, true_and]
    split_ifs <;> first | omega | simp_all
end DucciSmallDensity
