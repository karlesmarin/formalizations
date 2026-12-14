/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Disjoint zeros and sign order of the ring copies

Formalizes the theorem `th:disjuntos` for the scalar formula of `eq:anillo-quiral`. Proves the
existence of a positive zero by compactification of degree seven and the order of the sign in all
the copies for the parameter box of the paper. The earlier identity of the minors and the
positivity of the denominator of each copy are taken as data.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.RingZeros

/-- Conservative box, without the scale that only changes the units. -/
structure Box (t q r : ℝ) : Prop where
  tlo : 2 / 5 ≤ t
  thi : t ≤ 6 / 5
  qlo : 1 / 10 ≤ q
  qhi : q ≤ 2 / 5
  rlo : 1 / 5 ≤ r
  rhi : r ≤ 1 / 2

noncomputable section

/-- The polynomials are homogenized with the parameter d. At d = 1 the four scalar minors of the
paper are obtained. -/
def L (t x d : ℝ) := (x+4*d)^2 + t^2*x*d
def K (t x d : ℝ) := (x+(4+t^2)*d)^2 - 4*t^2*d^2
def P (t x d : ℝ) := (x+t^2*d)^2 + 4*x*d
def C (t q r x d : ℝ) := r*(2*q*r-1)*L t x d*d + 2*q*x*K t x d
def W (t q r x d : ℝ) := 8*q*(x+4*d) + r*(x+(4+t^2)*d)
def U (t q r x d : ℝ) :=
  2*C t q r x d - t*(8*q*x*(x+(4+t^2)*d)+r*P t x d)*d
def B (t q r x d : ℝ) :=
  r*(2*q*r-1)*K t x d*d + 2*q*(x*K t x d+t^2*P t x d*d) +
  16*q*t*(x+4*d)*d^2 + 2*r*t*(x+(4+t^2)*d)*d^2

/-- Numerator of the response in the real convention. -/
def N (t q r β a x d : ℝ) :=
  a*(U t q r x d ^ 2*d + β^2*x*t^2*W t q r x d ^ 2*d^4) -
    β*(x*B t q r x d ^ 2 + a^2*C t q r x d ^ 2*d)

variable {t q r x a b β : ℝ}

private theorem prod_bounds (h : Box t q r) :
    0 < 1-2*q*r ∧ 3/5 ≤ 1-2*q*r := by
  have hq : 0 < q := by linarith only [h.qlo]
  have hr : 0 < r := by linarith only [h.rlo]
  have hqr : q*r ≤ 2/5 * (1/2 : ℝ) := by gcongr; exact h.qhi; exact h.rhi
  constructor <;> linarith only [hqr]

private theorem u_lt (h : Box t q r) (hx : 0 ≤ x) :
    U t q r x 1 < 2 * C t q r x 1 := by
  have ht : 0 < t := by linarith only [h.tlo]
  have hq : 0 < q := by linarith only [h.qlo]
  have hr : 0 < r := by linarith only [h.rlo]
  unfold U P
  exact sub_lt_self _ (by positivity)

private theorem c_neg_base (h : Box t q r) : C t q r 0 1 ≤ 0 := by
  have hr : 0 < r := by linarith only [h.rlo]
  have hs := prod_bounds h
  unfold C L
  simp only [mul_zero,zero_mul,add_zero,mul_one,zero_add]
  exact le_of_lt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr
    (by linarith only [hs.1])) (by norm_num))

private theorem b_gt (h : Box t q r) (hx : 0 ≤ x) :
    C t q r x 1 < B t q r x 1 := by
  have ht : 0 < t := by linarith only [h.tlo]
  have hq : 0 < q := by linarith only [h.qlo]
  have hr : 0 < r := by linarith only [h.rlo]
  have hstep : 0 < 2-t*(1-2*q*r) := by
    nlinarith only [h.thi,show 0 < t*(q*r) by positivity]
  rw [← sub_pos, show B t q r x 1-C t q r x 1 =
    r*t*(2-t*(1-2*q*r))*(x+4+t^2)+2*q*t^2*((x+t^2)^2+4*x)+16*q*t*(x+4) by
      unfold B C L K P; ring]
  positivity

private theorem x_bound (h : Box t q r) (hx : 0 ≤ x) (hc : 0 < C t q r x 1) :
    1 / 100 < x := by
  have ht : 0 < t := by linarith only [h.tlo]
  have hq : 0 < q := by linarith only [h.qlo]
  have hr : 0 < r := by linarith only [h.rlo]
  have hl : 0 < L t x 1 := by unfold L; positivity
  have hk : K t x 1 < 2*L t x 1 := by
    have h₁ : t^2 ≤ 3/2 := by nlinarith only [ht,h.thi]
    have h₂ : (t^2)^2 ≤ 3 := by nlinarith only [h₁,sq_nonneg t]
    unfold K L
    nlinarith only [h₁,h₂,hx,sq_nonneg x]
  have h₃ := mul_le_mul_of_nonneg_left hk.le (show 0 ≤ 2*q*x by positivity)
  have h₄ : r*(1-2*q*r) < 4*q*x := by
    apply lt_of_mul_lt_mul_right _ hl.le
    unfold C at hc
    linarith only [h₃, hc]
  have h₅ : 1/5*(3/5 : ℝ) ≤ r*(1-2*q*r) :=
    mul_le_mul h.rlo (prod_bounds h).2 (by norm_num) hr.le
  linarith only [h₄, h₅, mul_le_mul_of_nonneg_right h.qhi hx]

private theorem increasing_left (h : Box t q r) (hx : 0 ≤ x) (hc : C t q r x 1 ≤ 0)
    (hβ : β ≤ 1) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    N t q r β a x 1 < N t q r β b x 1 := by
  have hu := u_lt h hx
  have hsq : 4*C t q r x 1^2 < U t q r x 1^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hu)
      (show 0 < -(2*C t q r x 1 + U t q r x 1) by linarith only [hc,hu])]
  have hcoef : β*(a+b) ≤ 4 := by
    linarith only [hb, hab, mul_le_mul_of_nonneg_right hβ (show 0 ≤ a+b by linarith)]
  have he : 0 < U t q r x 1^2 + β^2*x*t^2*W t q r x 1^2 - β*(a+b)*C t q r x 1^2 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hcoef (sq_nonneg (C t q r x 1)),
      show 0 ≤ β^2*x*t^2*W t q r x 1^2 by positivity]
  unfold N
  linarith only [mul_pos (sub_pos.mpr hab) he]

/-- Strict order of the sign, even if the response of another copy is multiplied by a different
positive factor. -/
theorem ordered_numerator (h : Box t q r) (hx : 0 ≤ x)
    (hβ : 0 < β) (hβ' : β ≤ 1/100000) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1/5000) (hn : 0 ≤ N t q r β a x 1) : 0 < N t q r β b x 1 := by
  rcases le_or_gt (C t q r x 1) 0 with hc|hc
  · exact lt_of_le_of_lt hn (increasing_left h hx hc (by linarith) ha.le hab (by linarith))
  have h₁ := b_gt h hx
  have h₂ := x_bound h hx hc
  have hb₀ : 0 < b := ha.trans hab
  have habx : a*b < x := by
    linarith only [h₂,mul_self_le_mul_self hb₀.le hb,mul_lt_mul_of_pos_right hab hb₀]
  have h₃ : 0 < x*B t q r x 1^2 - a*b*C t q r x 1^2 := by
    have hsq : C t q r x 1^2 ≤ B t q r x 1^2 := by gcongr
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right habx (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left hsq hx))
  have h₄ : 0 < a*N t q r β b x 1 := by
    have h₅ := mul_pos (mul_pos hβ (sub_pos.mpr hab)) h₃
    have h₆ := mul_nonneg hb₀.le hn
    unfold N at *
    linarith only [h₅,h₆]
  exact pos_of_mul_pos_right h₄ ha.le

private theorem scaling {d : ℝ} (hd : d ≠ 0) :
    N t q r β a (x/d) 1 = N t q r β a x d / d^7 := by
  have hl : L t (x/d) 1 = L t x d / d^2 := by unfold L; field_simp
  have hk : K t (x/d) 1 = K t x d / d^2 := by unfold K; field_simp
  have hp : P t (x/d) 1 = P t x d / d^2 := by unfold P; field_simp
  have hc : C t q r (x/d) 1 = C t q r x d / d^3 := by
    unfold C; rw [hl,hk]; field_simp
  have hu : U t q r (x/d) 1 = U t q r x d / d^3 := by
    unfold U; rw [hc,hp]; field_simp
  have hb : B t q r (x/d) 1 = B t q r x d / d^3 := by
    unfold B; rw [hk,hp]; field_simp
  have hw : W t q r (x/d) 1 = W t q r x d / d := by
    unfold W; field_simp
  unfold N
  rw [hc,hu,hb,hw]; field_simp

/-- The numerator has a positive zero. The compactification x = y/(1-y) transforms the asymptotic
sign into a polynomial evaluation at y = 1. -/
theorem exists_positive_zero (h : Box t q r) (hβ : 0 < β) (hβ' : β ≤ 1/100000)
    (ha : 0 < a) (ha' : a ≤ 1/5000) : ∃ x : ℝ, 0 < x ∧ N t q r β a x 1 = 0 := by
  let F : ℝ → ℝ := fun y => N t q r β a y (1-y)
  have hc : Continuous F := by
    unfold F N U B C W P K L
    fun_prop
  have h₀ : 0 < F 0 := by
    have H := increasing_left h (le_refl 0) (c_neg_base h)
      (show β ≤ 1 by linarith) (le_refl 0) ha (by linarith)
    have hzero : N t q r β 0 0 1 = 0 := by simp [N]
    rw [hzero] at H
    simpa only [F,sub_zero] using H
  have h₁ : F 1 < 0 := by
    have hq : 0 < q := by linarith only [h.qlo]
    have hval : F 1 = -(β * (2*q)^2) := by
      simp [F, N, B, K]
    rw [hval]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨h₁.le,h₀.le⟩)
  have hy₀ : 0 < y := hy.1.lt_of_ne (by rintro rfl; exact h₀.ne' hz)
  have hy₁ : y < 1 := hy.2.lt_of_ne (by rintro rfl; exact h₁.ne hz)
  have hd := sub_pos.mpr hy₁
  refine ⟨y/(1-y), div_pos hy₀ hd, ?_⟩
  rw [scaling hd.ne', show N t q r β a y (1-y) = 0 from hz, zero_div]

/-- Scalar expression of the physical amplitude at squared transfer s. Δ is the positive
denominator of the ring at the reduced transfer. -/
def response (f m t q r β a : ℝ) (Δ : ℝ → ℝ) (s : ℝ) :=
  m^2*t^4/(f * Δ (s/f^2)) * N t q r β a (s/f^2) 1

/-- T18. In any collection of copies with common geometry and β, the sets of positive zeros are
nonempty and pairwise disjoint. For a smaller α with nonnegative response, every larger α gives a
positive response. -/
theorem disjoint_zeros {ι : Type*} (h : Box t q r) {f : ℝ} (hf : 0 < f)
    (hβ : 0 < β) (hβ' : β ≤ 1/100000)
    (m α : ι → ℝ) (Δ : ι → ℝ → ℝ) (hm : ∀ i, 0 < m i)
    (hα : ∀ i, 0 < α i) (hα' : ∀ i, α i ≤ 1/5000) (hinj : Function.Injective α)
    (hΔ : ∀ i x, 0 < x → 0 < Δ i x) :
    let A := fun i => response f (m i) t q r β (α i) (Δ i)
    (∀ i, ∃ s : ℝ, 0 < s ∧ A i s = 0) ∧
    (∀ i j, α i < α j → ∀ s : ℝ, 0 < s → 0 ≤ A i s → 0 < A j s) ∧
    (∀ i j, i ≠ j → ∀ s : ℝ, 0 < s → A i s = 0 → A j s ≠ 0) := by
  intro A
  have ht : 0 < t := by linarith only [h.tlo]
  have pos (i : ι) (s : ℝ) (hs : 0 < s) : 0 < m i ^ 2*t^4/(f * Δ i (s/f^2)) := by
    have h₁ := hm i
    have h₂ := hΔ i (s/f^2) (by positivity)
    positivity
  have ordered (i j : ι) (hij : α i < α j) (s : ℝ) (hs : 0 < s) (hi : 0 ≤ A i s) :
      0 < A j s := by
    apply mul_pos (pos j s hs)
    exact ordered_numerator h (by positivity) hβ hβ' (hα i) hij (hα' j)
      (nonneg_of_mul_nonneg_right hi (pos i s hs))
  refine ⟨?_,ordered,?_⟩
  · intro i
    obtain ⟨x,hx,hzero⟩ := exists_positive_zero h hβ hβ' (hα i) (hα' i)
    refine ⟨x*f^2,by positivity,?_⟩
    unfold A response
    rw [mul_div_cancel_right₀ _ (by positivity : f^2 ≠ 0), hzero,mul_zero]
  · intro i j hij s hs hi hj
    rcases lt_or_gt_of_ne (hinj.ne hij) with hlt | hgt
    · exact (ordered i j hlt s hs hi.ge).ne' hj
    · exact (ordered j i hgt s hs hj.ge).ne' hi

end

end GHUX.RingZeros
