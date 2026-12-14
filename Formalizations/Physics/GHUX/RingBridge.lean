/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.AnalyticMinor
public import Formalizations.Physics.GHUX.BandPhase
public import Formalizations.Physics.GHUX.RingMatrix

/-!
# Identity of the ring propagator with two insertions

The starting point is the complex matrix of thirteen fields with the Majorana sites indicated in
the paper. The exact identity of four minors, the analytic denominator and its positivity at
positive real transfer are obtained. The phase condition, the multiplicities and the order of the
copies are transferred to the active entry of the inverse.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.RingMatrix
noncomputable section
open Matrix GHUX.Propagator GHUX.Minors
open scoped ComplexConjugate ComplexOrder Topology

def p (α : ℂ) (i : Fin 7) := if i = 4 then α else 0
def rsite (β : ℂ) (j : Fin 6) := if j = 3 then β else 0

def model (m t q r : ℝ) (α β : ℂ) := mass (coupling m t q r) (p α) (rsite β)
def delta (m t q r : ℝ) (α β : ℂ) := denominator (coupling m t q r) (p α) (rsite β)
def active (m t q r : ℝ) (α β : ℂ) (x : ℝ) :=
  amplitude (model m t q r α β) x (Sum.inl 0) (Sum.inl 0)

def weights (α β : ℂ) := source (p α) (rsite β)

private theorem sum_at (f : Finset Site → ℂ) :
    ∑ S ∈ (I ∪ J).powerset, f S = f ∅ + (f I + (f J + f (I ∪ J))) := by
  rw [show (I ∪ J).powerset = {∅,I,J,I ∪ J} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem expanded (C : Matrix Site Site ℂ) (α β : ℂ) :
    expansion C (weights α β) (star (weights α β)) E (I ∪ J) =
      conj α * minor C E I ^ 2 + β * minor C E J ^ 2 -
      α * (conj α*β) * minor C (E ∪ I) (I ∪ J) ^ 2 -
      conj β * (conj α*β) * minor C (E ∪ J) (I ∪ J) ^ 2 := by
  have hp (f : Site → ℂ) : ∏ i ∈ I, f i = f (.inl 4) := Finset.prod_singleton _ _
  have hq (f : Site → ℂ) : ∏ i ∈ J, f i = f (.inr 3) := Finset.prod_singleton _ _
  have hr (f : Site → ℂ) : ∏ i ∈ I ∪ J, f i = f (.inl 4)*f (.inr 3) := by
    rw [Finset.prod_union (by decide),hp,hq]
  simp only [expansion,sum_at,show E.card = 1 by decide,show I.card = 1 by decide,
    show J.card = 1 by decide,show (I ∪ J).card = 2 by decide,
    show Fintype.card Site = 13 by decide,Finset.card_empty,Finset.prod_empty,
    Finset.union_empty,hp,hq,hr]
  norm_num [weights,source,p,rsite]
  ring

variable {m t q r x : ℝ} {α β : ℂ}

private theorem off_support (α β : ℂ) (i : Site) (h : i ∉ I ∪ J) : weights α β i = 0 := by
  cases i <;> simp [I,J] at h <;> simp [weights,source,p,rsite,h]

private theorem active_eq (m t q r : ℝ) (α β : ℂ) (x : ℝ) :
    active m t q r α β x = physical (coupling m t q r) (p α) (rsite β) {0} x := by
  unfold physical
  rw [Matrix.det_unique]
  rfl

theorem delta_pos (m t q r : ℝ) (α β : ℂ) (hx : 0 < x) : 0 < delta m t q r α β x := by
  have hp : (0 : ℂ) < x := by exact_mod_cast hx
  exact ((Matrix.PosDef.one.smul hp).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self (model m t q r α β))).det_pos

theorem delta_analytic (m t q r : ℝ) (α β : ℂ) (x : ℝ) :
    AnalyticAt ℝ (delta m t q r α β) x :=
  GHUX.AnalyticMinor.analytic_denominator _ _ _ _

private theorem eq_expansion (m t q r : ℝ) (α β : ℂ) (hx : 0 < x) :
    delta m t q r α β x * active m t q r α β x =
      expansion (crossing (coupling m t q r) x) (weights α β) (star (weights α β)) E (I ∪ J) := by
  let C := crossing (coupling m t q r) x
  let w := weights α β
  have hw : ∀ i ∉ I ∪ J, star w i = 0 := fun i hi => by
    rw [Pi.star_apply,show w i = 0 from off_support _ _ _ hi,star_zero]
  have hu : IsUnit (doubled C w (star w)).det := by
    dsimp only [C,w,weights]
    rw [doubled_det _ _ _ hx]
    exact gram_unit _ hx
  have he := signed_minors C w (star w) E (I ∪ J) (by decide) (off_support α β) hw hu
  rw [active_eq,delta,← doubled_det _ _ _ hx,← doubled_active _ _ _ _ hx,
    show ({0} : Finset (Fin 7)).disjSum (∅ : Finset (Fin 6)) = E by decide]
  exact he

theorem four_minors (m t q r : ℝ) (α β : ℂ) (hx : 0 < x) :
    delta m t q r α β x * active m t q r α β x =
      ((m^2*t^4:ℝ):ℂ) * (conj α*(Band.leftTerm t q r ‖β‖ x : ℂ) -
        β*(Band.rightTerm t q r ‖α‖ x : ℂ)) := by
  have hz : shift x ^ 2 = -(x : ℂ) := by
    rw [shift, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hx.le, neg_one_mul]
  rw [eq_expansion _ _ _ _ _ _ hx,expanded,u_square _ _ _ _ hx,b_square _ _ _ _ hx,
    c_square _ _ _ _ hx,w_square _ _ _ _ hx]
  unfold Band.leftTerm Band.rightTerm
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj,
    mul_pow,hz]
  ring

theorem amplitude_eq (m t q r : ℝ) (α β : ℂ) (hx : 0 < x) :
    active m t q r α β x = Band.amplitude m t q r α β (delta m t q r α β) x := by
  apply mul_left_cancel₀ (delta_pos m t q r α β hx).ne'
  rw [four_minors _ _ _ _ _ _ hx,Band.amplitude,← mul_assoc,
    mul_div_cancel₀ _ (delta_pos m t q r α β hx).ne']

theorem active_phase (hb : RingZeros.Box t q r) (hm : 0 < m)
    (ha : 0 < ‖α‖) (ha' : ‖α‖ ≤ 1/5000) (hb' : 0 < ‖β‖) (hb'' : ‖β‖ ≤ 1/100000) :
    (∃ x : ℝ, 0 < x ∧ active m t q r α β x = 0) ↔ Band.aligned α β := by
  rw [← Band.phase_iff hb hm ha ha' hb' hb'' (fun _ hx => (delta_pos m t q r α β hx).ne')]
  exact exists_congr fun _ => and_congr_right fun hx => by rw [amplitude_eq _ _ _ _ _ _ hx]

theorem active_mass (ht : 0 < t) (hm : 0 < m) {n : ℝ} (hn : 0 < n)
    (α β : ℂ) (q r : ℝ) (hx : 0 < x) :
    active m t q r α β x = 0 ↔ active n t q r α β x = 0 := by
  rw [amplitude_eq _ _ _ _ _ _ hx,amplitude_eq _ _ _ _ _ _ hx]
  exact Band.mass_independent ht hm hn (delta_pos _ _ _ _ _ _ hx).ne'
    (delta_pos _ _ _ _ _ _ hx).ne' _ _ _ _

theorem active_band (hb : RingZeros.Box t q r) (hm : 0 < m)
    (ha : 0 < ‖α‖) (ha' : ‖α‖ ≤ 1/5000) (hb' : 0 < ‖β‖) (hb'' : ‖β‖ ≤ 1/100000)
    (h : Band.aligned α β) :
    ∃ (lo : ℝ) (hi : Option ℝ), 0 < lo ∧ (∀ y, hi = some y → lo < y) ∧
      (hi ≠ none ↔ RingZeros.B t q r 0 1 +
        Real.sqrt (‖α‖*‖β‖)*t*RingZeros.W t q r 0 1 < 0) ∧
      Band.Shape (active m t q r α β) (Set.Ioi 0) (Band.orders lo hi (‖β‖/‖α‖)) ∧
      ((Band.orders lo hi (‖β‖/‖α‖)).sum = Band.count lo hi (‖β‖/‖α‖) ∧
        (Band.count lo hi (‖β‖/‖α‖) = 1 ∨ Band.count lo hi (‖β‖/‖α‖) = 3)) := by
  obtain ⟨lo,hi,hlo,hhi,hh,⟨roots,hr,hz,ho⟩,hc⟩ :=
    Band.physical_band hb hm ha ha' hb' hb'' h (fun _ hx => (delta_pos m t q r α β hx).ne')
      (fun _ _ => delta_analytic _ _ _ _ _ _ _)
  refine ⟨lo,hi,hlo,hhi,hh,⟨roots,hr,?_,?_⟩,hc⟩
  · intro y
    rw [hz]
    exact and_congr_right fun hy => by rw [amplitude_eq _ _ _ _ _ _ hy]
  · refine (Multiset.map_congr rfl ?_).trans ho
    intro y hy
    apply analyticOrderAt_congr
    filter_upwards [eventually_gt_nhds (show 0 < y from ((hz y).mp hy).1)] with z hz'
    exact amplitude_eq _ _ _ _ _ _ hz'

theorem real_active {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m t q r : ℝ) (hx : 0 < x) :
    active m t q r a b x = (((m^2*t^4:ℝ):ℂ)/delta m t q r a b x) *
      (RingZeros.N t q r b a x 1 : ℂ) := by
  rw [amplitude_eq _ _ _ _ _ _ hx,Band.amplitude,Complex.norm_of_nonneg ha,
    Complex.norm_of_nonneg hb,Complex.conj_ofReal]
  unfold RingZeros.N Band.leftTerm Band.rightTerm
  push_cast
  ring

theorem active_sharp (m : ℝ) :
    let f := active m 1 (3/10) (2/5) ((1/10000 : ℝ):ℂ) ((1/100000000 : ℝ):ℂ)
    ∃ x ∈ Set.Ioo (0:ℝ) (79/100), ∃ y ∈ Set.Ioo (79/100:ℝ) 1, ∃ z ∈ Set.Ioo (1:ℝ) 40000,
      f x = 0 ∧ f y = 0 ∧ f z = 0 := by
  intro f
  obtain ⟨x,hx,y,hy,z,hz,hx',hy',hz'⟩ := Band.sharp
  have he (u : ℝ) (hu : 0 < u)
      (hn : RingZeros.N 1 (3/10) (2/5) (1/100000000) (1/10000) u 1 = 0) : f u = 0 := by
    unfold f
    rw [real_active (by norm_num) (by norm_num) _ _ _ _ hu,hn,Complex.ofReal_zero,mul_zero]
  exact ⟨x,hx,y,hy,z,hz,he x hx.1 hx',he y (by linarith only [hy.1]) hy',
    he z (zero_lt_one.trans hz.1) hz'⟩

def amplitudeInUnits (f m t q r a b s : ℝ) : ℂ :=
  active m t q r a b (s/f^2) / (f : ℂ)

theorem measured_response {a b s f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 0 < f) (hs : 0 < s) (m t q r : ℝ) :
    amplitudeInUnits f m t q r a b s =
      (RingZeros.response f m t q r b a (fun x => (delta m t q r a b x).re) s : ℂ) := by
  have hx : 0 < s/f^2 := by positivity
  have hd : ((delta m t q r a b (s/f^2)).re : ℂ) = delta m t q r a b (s/f^2) :=
    Complex.ext rfl (Complex.pos_iff.mp (delta_pos m t q r a b hx)).2
  rw [amplitudeInUnits,real_active ha hb _ _ _ _ hx,RingZeros.response]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,hd]
  ring

/-- Distinct positive insertions give ordered, pairwise disjoint zero sets. -/
theorem copies {ι : Type*} (h : RingZeros.Box t q r) {f b : ℝ} (hf : 0 < f)
    (hb : 0 < b) (hb' : b ≤ 1/100000) (m a : ι → ℝ)
    (hm : ∀ i, 0 < m i) (ha : ∀ i, 0 < a i)
    (ha' : ∀ i, a i ≤ 1/5000) (hinj : Function.Injective a) :
    let B := fun i => amplitudeInUnits f (m i) t q r (a i) b
    (∀ i, ∃ s : ℝ, 0 < s ∧ B i s = 0) ∧
    (∀ i j, a i < a j → ∀ s : ℝ, 0 < s → 0 ≤ (B i s).re → 0 < (B j s).re) ∧
    (∀ i j, i ≠ j → ∀ s : ℝ, 0 < s → B i s = 0 → B j s ≠ 0) := by
  intro B
  let Δ := fun i x => (delta (m i) t q r (a i) b x).re
  let A := fun i => RingZeros.response f (m i) t q r b (a i) (Δ i)
  have he (i : ι) (s : ℝ) (hs : 0 < s) : B i s = (A i s : ℂ) :=
    measured_response (ha i).le hb.le hf hs _ _ _ _
  have hd : ∀ i x, 0 < x → 0 < Δ i x := fun i x hx =>
    (Complex.pos_iff.mp (delta_pos _ _ _ _ _ _ hx)).1
  obtain ⟨hz,ho,hj⟩ := RingZeros.disjoint_zeros h hf hb hb' m a Δ hm ha ha' hinj hd
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨s,hs,hu⟩ := hz i
    refine ⟨s,hs,?_⟩
    rw [he i s hs,Complex.ofReal_eq_zero]
    exact hu
  · intro i j hij s hs
    rw [he i s hs,he j s hs,Complex.ofReal_re,Complex.ofReal_re]
    exact ho i j hij s hs
  · intro i j hij s hs
    rw [he i s hs,he j s hs,Ne,Complex.ofReal_eq_zero,Complex.ofReal_eq_zero]
    exact hj i j hij s hs

end
end GHUX.RingMatrix
