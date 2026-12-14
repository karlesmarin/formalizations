/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Global recovery of two Majorana phases by polarization

Formalizes the theorem `th:toro`. The phases modulo two pi are complex numbers of modulus one,
with the first phase fixed at one. A zero of one copy leaves two summands with known nonzero real
weights, different for each reading. The electron channel recovers the phases up to conjugation.
Two channels at two distinct zeros give uniqueness if the Jarlskog invariant does not vanish.

Only the orthogonality of the two mixing rows is used. The existence of the zeros and the
experimental separation of the intensities are prior hypotheses.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

open scoped ComplexConjugate

namespace GHUX.Phase

/-- Triple of phases, with the common phase eliminated. -/
def Normal (z : Fin 3 → ℂ) : Prop :=
  z 0 = 1 ∧ ∀ i, Complex.normSq (z i) = 1

/-- Intensity after annulling the third contribution. -/
noncomputable def pair (a b : ℝ) (u v : ℂ) : ℝ :=
  Complex.normSq ((a : ℂ) * u + (b : ℂ) * v)

/-- Simultaneous conjugation preserves the intensity for every real kernel. -/
theorem ee_reflection (c : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    Complex.normSq (∑ i, (c i : ℂ) * conj (z i)) =
      Complex.normSq (∑ i, (c i : ℂ) * z i) := by
  simpa only [map_sum, map_mul, Complex.conj_ofReal] using
    Complex.normSq_conj (∑ i, (c i : ℂ) * z i)

private theorem pair_expansion (a b : ℝ) (u v : ℂ) :
    pair a b u v = (a * a) * Complex.normSq u + (b * b) * Complex.normSq v +
      2 * a * b * (u * conj v).re := by
  unfold pair
  rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, map_mul, Complex.conj_ofReal,
    show (a : ℂ) * u * ((b : ℂ) * conj v) = ((a*b : ℝ) : ℂ) * (u * conj v) by
      rw [Complex.ofReal_mul]; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem projected {a b : ℝ} {u v u' v' : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : Complex.normSq u = Complex.normSq u') (hv : Complex.normSq v = Complex.normSq v')
    (h : pair a b u v = pair a b u' v') :
    (u * conj v).re = (u' * conj v').re := by
  rw [pair_expansion, pair_expansion, hu, hv] at h
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) (add_left_cancel h)

private theorem gram_reflection {z w : Fin 3 → ℂ} (hz : Normal z) (hw : Normal w)
    (h₁ : (z 1).re = (w 1).re) (h₂ : (z 2).re = (w 2).re)
    (h₃ : (z 1 * conj (z 2)).re = (w 1 * conj (w 2)).re) :
    w = z ∨ w = fun i => conj (z i) := by
  have sq (i : Fin 3) (hi : (z i).re = (w i).re) :
      (w i).im = (z i).im ∨ (w i).im = -(z i).im := by
    have H := (hw.2 i).trans (hz.2 i).symm
    rw [Complex.normSq_apply, Complex.normSq_apply, hi] at H
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [pow_two] using add_left_cancel H)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, h₁, h₂] at h₃
  have h : ((w 1).im = (z 1).im ∧ (w 2).im = (z 2).im) ∨
      ((w 1).im = -(z 1).im ∧ (w 2).im = -(z 2).im) := by
    by_cases h0 : (z 1).im = 0
    · have h0' : (w 1).im = 0 := by simpa [h0] using sq 1 h₁
      simpa [h0', h0] using sq 2 h₂
    rcases sq 1 h₁ with hh|hh
    · rw [hh] at h₃
      exact .inl ⟨hh, (mul_left_cancel₀ h0 (add_left_cancel h₃)).symm⟩
    · rw [hh, neg_mul, ← mul_neg] at h₃
      exact .inr ⟨hh, neg_eq_iff_eq_neg.mp (mul_left_cancel₀ h0 (add_left_cancel h₃)).symm⟩
  rcases h with ⟨r,s⟩|⟨r,s⟩
  · left
    funext i
    fin_cases i
    · exact hw.1.trans hz.1.symm
    · exact Complex.ext h₁.symm r
    · exact Complex.ext h₂.symm s
  · right
    funext i
    fin_cases i
    · change w 0 = conj (z 0)
      rw [hw.1, hz.1, map_one]
    · exact Complex.ext h₁.symm r
    · exact Complex.ext h₂.symm s

/-- T19(i). Three electron readings at three zeros, without excluding real phases. -/
theorem three_ee {z w : Fin 3 → ℂ} (hz : Normal z) (hw : Normal w)
    {a b c d f g : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (h₁ : pair a b (z 0) (z 1) = pair a b (w 0) (w 1))
    (h₂ : pair c d (z 0) (z 2) = pair c d (w 0) (w 2))
    (h₃ : pair f g (z 1) (z 2) = pair f g (w 1) (w 2)) :
    w = z ∨ w = fun i => conj (z i) := by
  have n (i) := (hz.2 i).trans (hw.2 i).symm
  apply gram_reflection hz hw
  · simpa only [hz.1, hw.1, one_mul, Complex.conj_re] using projected ha hb (n 0) (n 1) h₁
  · simpa only [hz.1, hw.1, one_mul, Complex.conj_re] using projected hc hd (n 0) (n 2) h₂
  · exact projected hf hg (n 1) (n 2) h₃

/-- The three complex areas of a unitarity triangle coincide up to orientation. The order of the
survivors is free. -/
theorem oriented_edges (p : Fin 3 → ℂ) (hs : p 0 + p 1 + p 2 = 0)
    (hj : (p 0 * conj (p 1)).im ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    (p i * conj (p j)).im ≠ 0 := by
  have h₂ : p 2 = -(p 0 + p 1) := eq_neg_of_add_eq_zero_right hs
  have h₁₂ : (p 1 * conj (p 2)).im ≠ 0 := by
    rw [show (p 1 * conj (p 2)).im = (p 0 * conj (p 1)).im by
      rw [h₂]; simp only [map_neg, map_add, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]; ring]
    exact hj
  have h₂₀ : (p 2 * conj (p 0)).im ≠ 0 := by
    rw [show (p 2 * conj (p 0)).im = (p 0 * conj (p 1)).im by
      rw [h₂]; simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]; ring]
    exact hj
  have flip {a b : ℂ} (h : (a * conj b).im ≠ 0) : (b * conj a).im ≠ 0 := by
    rw [mul_comm, ← starRingEnd_self_apply b, ← map_mul, Complex.conj_im]
    exact neg_ne_zero.mpr h
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact hj
    | exact h₁₂
    | exact h₂₀
    | exact flip hj
    | exact flip h₁₂
    | exact flip h₂₀

private theorem to_ratios {a b u v : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (u * conj a * conj (v * conj b)).im ≠ 0) :
    (u / a * conj (v / b)).im ≠ 0 := by
  have fact (x y : ℂ) (hy : y ≠ 0) :
      x * conj y = (Complex.normSq y : ℂ) * (x / y) := by
    rw [← Complex.mul_conj]; field_simp
  rw [fact _ _ ha, fact _ _ hb, map_mul, Complex.conj_ofReal,
    show (Complex.normSq a : ℂ) * (u / a) * ((Complex.normSq b : ℂ) * conj (v / b)) =
      ((Complex.normSq a * Complex.normSq b : ℝ) : ℂ) * (u / a * conj (v / b)) by
      rw [Complex.ofReal_mul]; ring] at h
  intro hn
  apply h
  simp only [Complex.mul_im, Complex.ofReal_im, hn, mul_zero, zero_mul, add_zero]

private theorem two_projections {u v u' v' r s : ℂ} {a b : ℝ}
    (hu : Complex.normSq u = Complex.normSq u') (hv : Complex.normSq v = Complex.normSq v')
    (ha : a ≠ 0) (hb : b ≠ 0) (hJ : (r * conj s).im ≠ 0)
    (he : pair a b u v = pair a b u' v')
    (hm : pair a b (r * u) (s * v) = pair a b (r * u') (s * v')) :
    u * conj v = u' * conj v' := by
  have h₁ := projected ha hb hu hv he
  have h₂ := projected ha hb
    (by rw [Complex.normSq_mul, Complex.normSq_mul, hu])
    (by rw [Complex.normSq_mul, Complex.normSq_mul, hv]) hm
  have aux (x y : ℂ) : r * x * conj (s * y) = (r * conj s) * (x * conj y) := by
    rw [map_mul]; ring
  rw [aux, aux, Complex.mul_re, Complex.mul_re (r * conj s) (u' * conj v'), h₁] at h₂
  exact Complex.ext h₁ (mul_left_cancel₀ hJ (sub_right_inj.mp h₂))

/-- T19(ii). Any two edges are used, with common vertex k. For the electron and muon rows only
orthogonality, absence of zeros in the first row and nonzero Jarlskog invariant are assumed. -/
theorem two_flavours {z w : Fin 3 → ℂ} (hz : Normal z) (hw : Normal w)
    (e μ : Fin 3 → ℂ) (he : ∀ i, e i ≠ 0)
    (ho : μ 0 * conj (e 0) + μ 1 * conj (e 1) + μ 2 * conj (e 2) = 0)
    (hJ : (μ 0 * conj (e 0) * conj (μ 1 * conj (e 1))).im ≠ 0)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hi : pair a b (z i) (z k) = pair a b (w i) (w k))
    (hj : pair c d (z j) (z k) = pair c d (w j) (w k))
    (hi' : pair a b (μ i / e i * z i) (μ k / e k * z k) =
           pair a b (μ i / e i * w i) (μ k / e k * w k))
    (hj' : pair c d (μ j / e j * z j) (μ k / e k * z k) =
           pair c d (μ j / e j * w j) (μ k / e k * w k)) :
    z = w := by
  have hn (l) := (hz.2 l).trans (hw.2 l).symm
  have hr {l : Fin 3} (hl : l ≠ k) : (μ l / e l * conj (μ k / e k)).im ≠ 0 :=
    to_ratios (he l) (he k) (oriented_edges (fun a => μ a * conj (e a)) ho hJ hl)
  have rel (l : Fin 3) : z l * conj (z k) = w l * conj (w k) := by
    have choices : l = i ∨ l = j ∨ l = k := by omega
    rcases choices with rfl|rfl|rfl
    · exact two_projections (hn _) (hn _) ha hb (hr hik) hi hi'
    · exact two_projections (hn _) (hn _) hc hd (hr hjk) hj hj'
    · rw [Complex.mul_conj, Complex.mul_conj, hn]
  have h := rel 0
  rw [hz.1, hw.1, one_mul, one_mul] at h
  have nz : conj (w k) ≠ 0 := by
    apply mt Complex.normSq_eq_zero.mpr
    rw [Complex.normSq_conj, hw.2]; exact one_ne_zero
  funext l
  exact mul_right_cancel₀ nz (by rw [← h, rel l, h])

end GHUX.Phase
