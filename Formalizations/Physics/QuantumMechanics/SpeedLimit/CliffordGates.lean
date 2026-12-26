/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.StabilizerFloor
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Clifford gates preserve the finite Gaussian states

`F` is a finite field of odd characteristic. Multiplications by quadratic phases, invertible affine
changes of variable and the Fourier transform are unitaries that map quadratic phases and point
masses to quadratic phases and point masses, up to scalars. Hence so does every product of them, and
the time floor for odd targets, starting from a free state and with Hermitian steps `‖H‖ ≤ J`
between gates, holds with the whole group they generate as free gates.

## Main results

* `QSL.CliffordGates.fourierGate_mem`: the Fourier transform is a free gate: Gaussian sums, by completing the square
* `QSL.CliffordGates.closure_le_freeGates`: every product of the generators is a free gate
* `QSL.CliffordGates.clifford_floor`: time floor with Clifford control

## References

* D. Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. 47 (2006)
  122107 (nonnegative Wigner function of stabilizer states).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open QSL.Qudit QSL.FiniteParity QSL.StabilizerFloor
open QSL.TwoQubit (act)

namespace QSL.CliffordGates

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
lemma act_apply (C : Matrix F F ℂ) (v : EuclideanSpace ℂ F) (y : F) :
    act C v y = ∑ x, C y x * v x := by
  simp [act, Matrix.mulVec, dotProduct]

/-- The unitaries that map free states to free states. -/
def freeGates (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Submonoid (Matrix F F ℂ) where
  carrier := {C | C ∈ Matrix.unitaryGroup F ℂ ∧ ∀ g ∈ free F, act C g ∈ free F}
  one_mem' := ⟨one_mem _, fun g hg => by rwa [act_one]⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, fun g hg => by
    rw [act_mul]; exact ha.2 _ (hb.2 _ hg)⟩

/-- To be a free gate it is enough to map quadratic phases and point masses to multiples of such. -/
lemma mem_freeGates {C : Matrix F F ℂ} (hC : C ∈ Matrix.unitaryGroup F ℂ)
    (h1 : ∀ (χ : AddChar F ℂ) (a b : F), ∃ c : ℂ,
      (∃ (χ' : AddChar F ℂ) (a' b' : F), ∀ y, ∑ x, C y x * phase χ a b x = c * phase χ' a' b' y) ∨
        ∃ k, ∀ y, ∑ x, C y x * phase χ a b x = c * point k y)
    (h2 : ∀ k : F, ∃ c : ℂ,
      (∃ (χ' : AddChar F ℂ) (a' b' : F), ∀ y, ∑ x, C y x * point k x = c * phase χ' a' b' y) ∨
        ∃ k', ∀ y, ∑ x, C y x * point k x = c * point k' y) :
    C ∈ freeGates F := by
  refine ⟨hC, fun g hg => ?_⟩
  obtain ⟨hn, c, hc⟩ := hg
  refine ⟨(norm_act_of_mem hC g).trans hn, ?_⟩
  have key : ∀ f : F → ℂ, (∀ x, g x = c * f x) → ∀ y, act C g y = c * ∑ x, C y x * f x := by
    intro f hf y
    rw [act_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hf]; ring
  rcases hc with ⟨χ, a, b, h⟩ | ⟨k, h⟩
  · obtain ⟨d, ⟨χ', a', b', h'⟩ | ⟨k', h'⟩⟩ := h1 χ a b
    · exact ⟨c * d, Or.inl ⟨χ', a', b', fun y => by rw [key _ h, h', mul_assoc]⟩⟩
    · exact ⟨c * d, Or.inr ⟨k', fun y => by rw [key _ h, h', mul_assoc]⟩⟩
  · obtain ⟨d, ⟨χ', a', b', h'⟩ | ⟨k', h'⟩⟩ := h2 k
    · exact ⟨c * d, Or.inl ⟨χ', a', b', fun y => by rw [key _ h, h', mul_assoc]⟩⟩
    · exact ⟨c * d, Or.inr ⟨k', fun y => by rw [key _ h, h', mul_assoc]⟩⟩

omit [DecidableEq F] in
lemma star_addChar_mul (χ : AddChar F ℂ) (x : F) : star (χ x) * χ x = 1 := by
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  simp

omit [DecidableEq F] in
/-- Every character is a multiple of a primitive one. -/
lemma exists_mulShift {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (χ : AddChar F ℂ) :
    ∃ c : F, ∀ x, χ x = ψ (c * x) := by
  have hb : Function.Bijective ψ.mulShift :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨AddChar.to_mulShift_inj_of_isPrimitive hψ, AddChar.card_eq.symm⟩
  obtain ⟨c, hc⟩ := hb.2 χ
  exact ⟨c, fun x => by rw [← hc, AddChar.mulShift_apply]⟩

section Phase

/-- Multiplication by a quadratic phase. For `a = 0` it is a shift of momentum. -/
def phaseGate (ψ : AddChar F ℂ) (a b : F) : Matrix F F ℂ := Matrix.diagonal (phase ψ a b)

lemma phaseGate_sum (ψ : AddChar F ℂ) (a b : F) (f : F → ℂ) (y : F) :
    ∑ x, phaseGate ψ a b y x * f x = phase ψ a b y * f y := by
  simp [phaseGate, Matrix.diagonal_apply]

theorem phaseGate_mem {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a b : F) :
    phaseGate ψ a b ∈ freeGates F := by
  refine mem_freeGates ?_ (fun χ a' b' => ?_) fun k => ?_
  · rw [Matrix.mem_unitaryGroup_iff', phaseGate, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext x
    exact star_addChar_mul ψ _
  · obtain ⟨c, hc⟩ := exists_mulShift hψ χ
    refine ⟨1, Or.inl ⟨ψ, a + c * a', b + c * b', fun y => ?_⟩⟩
    rw [phaseGate_sum, one_mul, ← phase_mul_phase]
    congr 1
    unfold phase
    rw [hc]
    congr 1
    ring
  · refine ⟨phase ψ a b k, Or.inr ⟨k, fun y => ?_⟩⟩
    rw [phaseGate_sum]
    unfold point
    split_ifs with h
    · rw [h]
    · simp

end Phase

section Affine

/-- The affine change of variable `(C v) y = v (u y + d)`. -/
def affineGate (u d : F) : Matrix F F ℂ := fun y x => if x = u * y + d then 1 else 0

lemma affineGate_sum (u d : F) (f : F → ℂ) (y : F) :
    ∑ x, affineGate u d y x * f x = f (u * y + d) := by
  simp [affineGate]

theorem affineGate_mem {u : F} (hu : u ≠ 0) (d : F) : affineGate u d ∈ freeGates F := by
  refine mem_freeGates ?_ (fun χ a b => ?_) fun k => ?_
  · rw [Matrix.mem_unitaryGroup_iff]
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply]
    rw [affineGate_sum]
    unfold affineGate
    have : u * y + d = u * z + d ↔ y = z := by
      rw [add_left_inj, mul_right_inj' hu]
    simp only [this]
    split_ifs <;> simp
  · refine ⟨χ (a * d ^ 2 + b * d), Or.inl ⟨χ, a * u ^ 2, 2 * a * u * d + b * u, fun y => ?_⟩⟩
    rw [affineGate_sum]
    unfold phase
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  · refine ⟨1, Or.inr ⟨u⁻¹ * (k - d), fun y => ?_⟩⟩
    rw [affineGate_sum, one_mul]
    unfold point
    have : u * y + d = k ↔ y = u⁻¹ * (k - d) := by
      rw [eq_inv_mul_iff_mul_eq₀ hu, eq_sub_iff_add_eq]
    simp only [this]

end Affine

section Fourier

/-- The Fourier transform `(C v) y = |F|^{-1/2} ∑ ψ (- y x) v x`. -/
def fourierGate (ψ : AddChar F ℂ) : Matrix F F ℂ :=
  fun y x => (((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ) * ψ (-(y * x))

lemma sum_linear {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (b : F) :
    ∑ x, ψ (b * x) = if b = 0 then (Fintype.card F : ℂ) else 0 := by
  have := AddChar.sum_mulShift b hψ
  simp only [mul_comm b]
  simpa using this

lemma fourierGate_unitary {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    fourierGate ψ ∈ Matrix.unitaryGroup F ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcard : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs : (((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ)
      * (Fintype.card F : ℂ) = 1 := by
    have : (Real.sqrt (Fintype.card F))⁻¹ * (Real.sqrt (Fintype.card F))⁻¹ * (Fintype.card F : ℝ)
        = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hcard.le, inv_mul_cancel₀ hcard.ne']
    exact_mod_cast this
  have e : ∀ x, fourierGate ψ y x * (star (fourierGate ψ)) x z
      = (((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ)
        * ψ ((z - y) * x) := by
    intro x
    rw [Matrix.star_apply]
    unfold fourierGate
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
      show (z - y) * x = -(y * x) + - -(z * x) by ring, AddChar.map_add_eq_mul]
    ring
  simp only [e]
  rw [← Finset.mul_sum, sum_linear hψ]
  by_cases h : y = z
  · rw [ite_eq_left (by rw [h, sub_self]), ite_eq_left h, hs]
  · rw [ite_eq_right (fun h' => h (sub_eq_zero.1 h').symm), ite_eq_right h, mul_zero]

/-- **The Fourier transform is a free gate**: Gaussian sums, by completing the square. -/
theorem fourierGate_mem (h2 : (2 : F) ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    fourierGate ψ ∈ freeGates F := by
  refine mem_freeGates (fourierGate_unitary hψ) (fun χ a b => ?_) fun k => ?_
  · obtain ⟨c, hc⟩ := exists_mulShift hψ χ
    have e : ∀ y, ∑ x, fourierGate ψ y x * phase χ a b x
        = (((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ) *
          ∑ x, ψ (c * a * x ^ 2 + (c * b - y) * x) := by
      intro y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold fourierGate phase
      rw [hc, mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    by_cases hA : c * a = 0
    · refine ⟨(((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ) * Fintype.card F,
        Or.inr ⟨c * b, fun y => ?_⟩⟩
      rw [e]
      simp only [hA, zero_mul, zero_add]
      rw [sum_linear hψ, mul_assoc]
      unfold point
      by_cases hy : y = c * b
      · simp [hy]
      · rw [ite_eq_right (fun h' => hy (sub_eq_zero.1 h').symm), ite_eq_right hy]
        simp
    · set A := c * a with hAdef
      have h4 : (4 : F) = 2 ^ 2 := by norm_num
      refine ⟨(((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ) * (∑ x, ψ (A * x ^ 2))
          * ψ (-(c * b) ^ 2 / (4 * A)),
        Or.inl ⟨ψ, -1 / (4 * A), 2 * (c * b) / (4 * A), fun y => ?_⟩⟩
      rw [e]
      have sq : ∑ x, ψ (A * x ^ 2 + (c * b - y) * x)
          = (∑ x, ψ (A * x ^ 2)) * ψ (-(c * b - y) ^ 2 / (4 * A)) := by
        rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight ((c * b - y) / (2 * A)))
          fun x => ψ (A * x ^ 2) * ψ (-(c * b - y) ^ 2 / (4 * A))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        rw [Equiv.coe_addRight, h4]
        field_simp
        ring
      rw [sq]
      unfold phase
      rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul]
      congr 3
      rw [h4]
      field_simp
      ring
  · refine ⟨(((Real.sqrt (Fintype.card F))⁻¹ : ℝ) : ℂ), Or.inl ⟨ψ, 0, -k, fun y => ?_⟩⟩
    have : ∀ x, fourierGate ψ y x * point k x = if x = k then fourierGate ψ y x else 0 := by
      intro x
      unfold point
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold fourierGate phase
    congr 2
    ring

end Fourier

/-- The generators: quadratic phases, affine changes of variable, Fourier transform. -/
def generators (ψ : AddChar F ℂ) : Set (Matrix F F ℂ) :=
  {C | (∃ a b, C = phaseGate ψ a b) ∨ (∃ u d, u ≠ 0 ∧ C = affineGate u d) ∨ C = fourierGate ψ}

/-- **Every product of the generators is a free gate.** -/
theorem closure_le_freeGates (h2 : (2 : F) ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    Submonoid.closure (generators ψ) ≤ freeGates F := by
  rw [Submonoid.closure_le]
  rintro C (⟨a, b, rfl⟩ | ⟨u, d, hu, rfl⟩ | rfl)
  · exact phaseGate_mem hψ a b
  · exact affineGate_mem hu d
  · exact fourierGate_mem h2 hψ

open scoped Matrix.Norms.L2Operator in
/-- **Time floor with Clifford control.** Between gates of the group generated above, a Hermitian
interaction of norm at most `J` acts; preparing an odd state from a free one takes
`J ∑ τ ≥ π/4 - arccos (1 - e)`. -/
theorem clifford_floor (h2 : (2 : F) ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {J : ℝ}
    (l : List (Segment F))
    (hl : ∀ s ∈ l, 0 ≤ s.τ ∧ s.H.IsHermitian ∧ ‖s.H‖ ≤ J ∧ s.C ∈ Submonoid.closure (generators ψ))
    {g t : EuclideanSpace ℂ F} (hg : g ∈ free F) (ht : ‖t‖ = 1) (hodd : ∀ x, t (-x) = -t x)
    {e : ℝ} (he : 1 - e ≤ ‖inner ℂ t (QSL.FreeOrbit.run (l.map Segment.toStep) g)‖) :
    Real.pi / 4 - Real.arccos (1 - e) ≤ J * (l.map Segment.τ).sum := by
  refine pi_div_four_sub_le_time l (fun s hs => ?_) hg ht hodd he
  obtain ⟨h1, h3, h4, h5⟩ := hl s hs
  have := closure_le_freeGates h2 hψ h5
  exact ⟨h1, h3, h4, this.1, this.2⟩

end QSL.CliffordGates
