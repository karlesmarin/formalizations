/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.FiniteParity
public import Formalizations.Physics.QuantumMechanics.SpeedLimit.FreeOrbitFloor

/-!
# A time floor for leaving the finite Gaussian states

`R` is a finite commutative ring. The free states are the unit vectors proportional to a quadratic
phase `x ↦ χ (a x² + b x)` or to a point mass (for `R = ZMod p`, `p` an odd prime: the stabilizer
states). The free gates are the unitaries that map free states to free states; they are
instantaneous. Between them a Hermitian `H` with `‖H‖ ≤ J`, which may change from step to step, acts
for a time `τ`. Preparing any odd unit vector (`t (-x) = - t x`) from a free state, with overlap at
least `1 - e`, takes `J ∑ τ ≥ π/4 - arccos (1 - e)`.

## Main results

* `QSL.StabilizerFloor.parity_nonneg`: free states have nonnegative parity
* `QSL.StabilizerFloor.pi_div_four_sub_le_time`: time floor for odd targets over a finite ring
* `QSL.StabilizerFloor.single_mem_free`: not vacuous: point masses are free states
* `QSL.StabilizerFloor.admissible_one`: not vacuous: any Hermitian `H` with `‖H‖ ≤ J`, followed by the trivial gate, is admissible
* `QSL.StabilizerFloor.phase_mul_phase`: control: the product of two quadratic phases of the same character is a quadratic phase

## References

* D. Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. 47 (2006)
  122107 (nonnegative Wigner function of stabilizer states).
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator
open QSL.Qudit QSL.FreeOrbit QSL.FiniteParity NormedSpace
open QSL.TwoQubit (act)

namespace QSL.StabilizerFloor

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- The parity `(P v) x = v (-x)`. -/
def parity : EuclideanSpace ℂ R →ₗ[ℂ] EuclideanSpace ℂ R where
  toFun v := WithLp.toLp 2 fun x => v (-x)
  map_add' u v := by ext x; simp
  map_smul' c v := by ext x; simp

omit [CommRing R] [DecidableEq R] in
lemma inner_eq (u v : EuclideanSpace ℂ R) : inner ℂ u v = ∑ x, star (u x) * v x := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

omit [DecidableEq R] in
lemma parity_symm (u v : EuclideanSpace ℂ R) :
    inner ℂ (parity u) v = inner ℂ u (parity v) := by
  rw [inner_eq, inner_eq, ← Equiv.sum_comp (Equiv.neg R)]
  simp [parity]

omit [Fintype R] [DecidableEq R] in
lemma parity_parity [Fintype R] (u : EuclideanSpace ℂ R) : parity (parity u) = u := by
  ext x; simp [parity]

/-- The free states: unit vectors proportional to a quadratic phase or to a point mass. -/
def free (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] : Set (EuclideanSpace ℂ R) :=
  {v | ‖v‖ = 1 ∧ ∃ c : ℂ, (∃ (χ : AddChar R ℂ) (a b : R), ∀ x, v x = c * phase χ a b x) ∨
    ∃ k : R, ∀ x, v x = c * point k x}

omit [CommRing R] [DecidableEq R] in
lemma re_scaled_nonneg [CommRing R] (c : ℂ) (f : R → ℂ)
    (h : 0 ≤ (∑ x, star (f x) * f (-x)).re) :
    0 ≤ (∑ x, star (c * f x) * (c * f (-x))).re := by
  have e : ∑ x, star (c * f x) * (c * f (-x))
      = ((‖c‖ ^ 2 : ℝ) : ℂ) * ∑ x, star (f x) * f (-x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ((‖c‖ ^ 2 : ℝ) : ℂ) = star c * c := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [this, star_mul']; ring
  rw [e, Complex.re_ofReal_mul]
  positivity

/-- **Free states have nonnegative parity.** -/
theorem parity_nonneg {v : EuclideanSpace ℂ R} (hv : v ∈ free R) :
    0 ≤ (inner ℂ v (parity v)).re := by
  obtain ⟨_, c, ⟨χ, a, b, h⟩ | ⟨k, h⟩⟩ := hv
  · rw [inner_eq]
    simpa [parity, h] using re_scaled_nonneg c _ (parity_phase_nonneg χ a b)
  · rw [inner_eq]
    simpa [parity, h] using re_scaled_nonneg c _ (parity_point_nonneg k)

/-- A segment: duration `τ`, interaction `H`, then an instantaneous gate `C`. -/
structure Segment (R : Type*) where
  /-- duration -/
  τ : ℝ
  /-- interaction -/
  H : Matrix R R ℂ
  /-- free gate applied at the end -/
  C : Matrix R R ℂ

/-- Admissible segments: `H` Hermitian with `‖H‖ ≤ J`, and `C` a unitary preserving free states. -/
structure Segment.Admissible (J : ℝ) (s : Segment R) : Prop where
  nonneg : 0 ≤ s.τ
  herm : s.H.IsHermitian
  bound : ‖s.H‖ ≤ J
  unitary : s.C ∈ Matrix.unitaryGroup R ℂ
  maps : ∀ g ∈ free R, act s.C g ∈ free R

/-- The step made by a segment. -/
def Segment.toStep (s : Segment R) : Step (EuclideanSpace ℂ R) where
  τ := s.τ
  U v := act s.C (act (exp ((-(Complex.I * s.τ)) • s.H)) v)
  G v := act s.C v

lemma Segment.Admissible.toStep {J : ℝ} {s : Segment R} (h : s.Admissible J) :
    s.toStep.Admissible (free R) J := by
  set Y := (-(Complex.I * s.τ)) • s.H with hY
  have hsk : Yᴴ = -Y := by
    rw [hY, Matrix.conjTranspose_smul, h.herm.eq, ← neg_smul]
    congr 1
    simp
  have hU := exp_mem_unitaryGroup Y hsk
  have hn : ‖Y‖ ≤ J * s.τ := by
    rw [hY, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg h.nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right h.bound h.nonneg
  refine ⟨fun v hv => ?_, fun u v _ _ => ?_, h.maps, fun v hv => ?_⟩
  · exact (norm_act_of_mem h.unitary _).trans ((norm_act_of_mem hU v).trans hv)
  · exact (fsAngle_act_act h.unitary _ _).trans (fsAngle_act_act hU u v)
  · refine (fsAngle_act_act h.unitary _ _).le.trans (le_trans ?_ hn)
    have := fsAngle_exp_add_exp_le 0 Y (by simp) hsk v hv
    rw [zero_add, exp_zero, act_one] at this
    exact this

/-- **Time floor for odd targets over a finite ring.** The dynamics is explicit:
steps `exp (-i τ H)` followed by free gates. -/
theorem pi_div_four_sub_le_time {J : ℝ} (l : List (Segment R)) (hl : ∀ s ∈ l, s.Admissible J)
    {g t : EuclideanSpace ℂ R} (hg : g ∈ free R) (ht : ‖t‖ = 1) (hodd : ∀ x, t (-x) = -t x)
    {e : ℝ} (he : 1 - e ≤ ‖inner ℂ t (run (l.map Segment.toStep) g)‖) :
    Real.pi / 4 - Real.arccos (1 - e) ≤ J * (l.map Segment.τ).sum := by
  have h := QSL.FreeOrbit.pi_div_four_sub_le_time (free R) (fun g hg => hg.1) J
    (l.map Segment.toStep)
    (by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
      exact (hl s' hs').toStep)
    parity parity_symm parity_parity (fun g hg => parity_nonneg hg) hg ht
    (by ext x; simpa [parity] using hodd x) he
  simpa [List.map_map, Function.comp_def, Segment.toStep] using h

/-- Not vacuous: point masses are free states. -/
theorem single_mem_free (k : R) : EuclideanSpace.single k (1 : ℂ) ∈ free R := by
  refine ⟨by simp, 1, Or.inr ⟨k, fun x => ?_⟩⟩
  simp [point]

/-- Not vacuous: any Hermitian `H` with `‖H‖ ≤ J`, followed by the trivial gate, is admissible. -/
theorem admissible_one {J τ : ℝ} (hτ : 0 ≤ τ) {H : Matrix R R ℂ} (hH : H.IsHermitian)
    (hJ : ‖H‖ ≤ J) : (⟨τ, H, 1⟩ : Segment R).Admissible J :=
  ⟨hτ, hH, hJ, one_mem _, fun g hg => by rwa [act_one]⟩

omit [Fintype R] [DecidableEq R] in
/-- Control: the product of two quadratic phases of the same character is a quadratic phase. -/
theorem phase_mul_phase (χ : AddChar R ℂ) (a b a' b' x : R) :
    phase χ a b x * phase χ a' b' x = phase χ (a + a') (b + b') x := by
  unfold phase
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

end QSL.StabilizerFloor
