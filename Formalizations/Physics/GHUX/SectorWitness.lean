/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Dilation
public import Formalizations.Physics.GHUX.SectorSites
public import Formalizations.Physics.GHUX.Separation

/-!
# Single-channel counterexample for every list without half-plane

The nonzero phases and the prescribed side sign for each source are used. The convex separation
provides equilibrium weights. The real dilation adds an active channel and sites without sources,
with x=1. K is computed as diagonal and a null response with nonzero conservative field is
proved.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Sector
open Matrix
open scoped ComplexConjugate

variable {S : Type} [Fintype S] [DecidableEq S]
variable {b : S → ℂ} {j w v : S → ℝ} {t : ℝ}

def src : S ↪ World S := ⟨fun i => Sum.inl (Sum.inl i),by
  intro i k he
  exact Sum.inl.inj (Sum.inl.inj he)⟩

def probe (S : Type) : Unit ↪ World S :=
  ⟨fun _ => Sum.inl (Sum.inr ()),fun _ _ _ => Subsingleton.elim _ _⟩

def localBlock (j : S → ℝ) := diagonal fun i => (j i:ℂ)/2

def profile (v : S → ℝ) (t : ℝ) : Matrix S Unit ℂ :=
  Matrix.of fun i _ => (t:ℂ)*(v i:ℂ)

theorem source_read (j v : S → ℝ) (t : ℝ) :
    restrict (liftReal (candidate j v t)) (pick src) = localBlock j := by
  rw [restrict,selected]
  ext i k
  change (↑(candidate j v t (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k))):ℂ) =
    localBlock j i k
  by_cases he : i=k <;> simp [candidate,dilate,arrow,signWorld,signLane,
    localBlock,he]
  ring

theorem signal_read (j v : S → ℝ) (t : ℝ) :
    feed (liftReal (candidate j v t)) (pick src) (pick (probe S)) =
    profile v (scale (lengthSq v) t) := by
  rw [feed,selected]
  ext i k
  change (↑(candidate j v t (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ()))):ℂ) =
    (↑(scale (lengthSq v) t):ℂ)*(v i:ℂ)
  simp [candidate,dilate,arrow,col]
  ring

def divisor (z : ℂ) := 1 + Complex.normSq z/4
def factor (z : ℂ) := conj z/(divisor z:ℂ)

private theorem div_ne (z : ℂ) : (divisor z:ℂ) ≠ 0 := by
  have hh := Complex.normSq_nonneg z
  exact_mod_cast (show divisor z ≠ 0 by unfold divisor; positivity)

private theorem inverse_scalar {z : ℂ} {a : ℝ} (hz : z ≠ 0) (ha : a*a=1) :
    ((conj z)⁻¹ + (a:ℂ)/2*z*((a:ℂ)/2))*factor z = 1 := by
  have hc : conj z ≠ 0 := by simpa using hz
  have he : (a:ℂ)*(a:ℂ) = 1 := by exact_mod_cast ha
  have hm : (a:ℂ)/2*z*((a:ℂ)/2) = z/4 := by linear_combination z*he/4
  have hd : (divisor z:ℂ) = 1 + z*conj z/4 := by
    rw [Complex.mul_conj,divisor]
    push_cast
    rfl
  have hn := div_ne z
  rw [hm,factor,← mul_div_assoc,div_eq_iff hn,one_mul,hd,add_mul,inv_mul_cancel₀ hc]
  ring

theorem diagonal_core (hb : ∀ i, b i ≠ 0) (hj : ∀ i, j i*j i = 1) :
    IsUnit (core b (localBlock j)).det ∧
    (core b (localBlock j))⁻¹ = diagonal (fun i => factor (b i)) := by
  let A := core b (localBlock j)
  let B := diagonal (fun i => factor (b i))
  have he : A*B = 1 := by
    simp only [A,B,core,localBlock,diagonal_mul_diagonal,diagonal_add]
    rw [show (fun i => ((conj (b i))⁻¹ + (j i:ℂ)/2 * b i * ((j i:ℂ)/2)) *
      factor (b i)) = fun _ => 1 from funext (fun i => inverse_scalar (hb i) (hj i))]
    exact diagonal_one
  have hi := congrArg Matrix.det he
  rw [det_mul,det_one] at hi
  exact ⟨isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hi ▸ one_ne_zero : A.det*B.det ≠ 0)),
    inv_eq_right_inv he⟩

theorem exact_cancellation (hb : ∀ i, b i ≠ 0) (hj : ∀ i, j i*j i = 1)
    (hw : Balance b w) (t : ℝ) :
    response (profile (weight b w) t) b (localBlock j) = 0 := by
  rw [response,(diagonal_core hb hj).2,Matrix.mul_assoc]
  ext i k
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have hv := congrArg (fun z : ℂ => (t:ℂ)^2*conj z) hw.vanishes
  simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,map_zero,mul_zero] at hv
  refine Eq.trans ?_ hv
  apply Finset.sum_congr rfl
  intro a _
  rw [diagonal_mul,conjTranspose_apply]
  change conj ((t:ℂ)*(weight b w a:ℂ)) * (factor (b a) * ((t:ℂ)*(weight b w a:ℂ))) = _
  rw [map_mul,Complex.conj_ofReal,Complex.conj_ofReal,factor]
  have hs : (weight b w a:ℂ)^2 = w a*(divisor (b a):ℂ) := by
    rw [← Complex.ofReal_pow,hw.square,divisor,Complex.ofReal_mul]
  have hd := div_ne (b a)
  field_simp
  linear_combination (t:ℂ)^2*conj (b a)*hs

omit [DecidableEq S] in
theorem nonzero_signal (hv : v ≠ 0) (ht : 0 < t) :
    profile v (scale (lengthSq v) t) *ᵥ (fun _ => 1) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hn := lengthSq_nonneg v
  have hp : 0 < scale (lengthSq v) t := by unfold scale; positivity
  intro hz
  have hh := congrFun hz i
  simp [profile,mulVec,dotProduct,hp.ne',show v i ≠ 0 from hi] at hh

theorem one_channel (hj : ∀ i, j i*j i = 1) (hb : ∀ i, b i ≠ 0) (hn : ¬ HalfPlane b) :
    ∃ H, Network (signWorld j) (Real.sqrt 1) H ∧
      observed H src (probe S) b = 0 ∧ field H src (probe S) *ᵥ (fun _ => 1) ≠ 0 := by
  obtain ⟨w,hw⟩ := balance_of_no_halfplane hn
  let v := weight b w
  obtain ⟨t,ht,hd⟩ := small_parameter hj v
  let A := candidate j v t
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have hs : Aᵀ = A := candidate_sym j v t
  refine ⟨A⁻¹,⟨sign_sq hj,by rw [transpose_nonsing_inv,hs],?_⟩,?_,?_⟩
  · rw [Real.sqrt_one,mul_one]
    exact candidate_law hj _ _ ha
  · have hc : liftReal A⁻¹ * liftReal A = 1 := by rw [← lift_mul,nonsing_inv_mul _ ha,lift_one]
    have hk : IsUnit (core b (restrict (liftReal A) (pick src))).det := by
      rw [show A = _ from rfl,source_read]
      exact (diagonal_core hb hj).1
    rw [observed,factorization hc (lift_adjoint hs) hb hk,show A = _ from rfl,signal_read,
      source_read]
    exact exact_cancellation hb hj hw _
  · rw [field,nonsing_inv_nonsing_inv _ ha,← selected,← feed,show A = _ from rfl,signal_read]
    exact nonzero_signal hw.nonzero ht

/-- All finite networks with designated sources and active channels, up to ordering
sites by the sign of their side as in Network.reorder. -/
def Universal (j : S → ℝ) (b : S → ℂ) : Prop :=
  ∀ (I E : Type) [Fintype I] [DecidableEq I] [Fintype E] (g : I → ℝ) (x : ℝ)
    (H : Matrix I I ℝ) (s : S ↪ I) (e : E ↪ I),
    0 < x → Network g (Real.sqrt x) H → (∀ i, g (s i) = j i) →
    (∀ i, g (e i) = 1) → (∀ i k, s i ≠ e k) →
    ∀ v : E → ℂ, observed H s e b *ᵥ v = 0 ↔ field H s e *ᵥ v = 0

theorem universal_iff (hj : ∀ i, j i*j i = 1) (hb : ∀ i, b i ≠ 0) :
    HalfPlane b ↔ Universal j b := by
  constructor
  · intro hp I E _ _ _ g x H s e hx hh _ _ _ v
    exact network_kernel hh (Real.sqrt_pos.mpr hx) hp s e v
  · intro hu
    by_contra hn
    obtain ⟨H,hh,hz,he⟩ := one_channel hj hb hn
    apply he
    apply (hu (World S) Unit (signWorld j) 1 H src (probe S) one_pos hh
      (fun _ => rfl) (fun _ => rfl) (by
        intro i k he
        change (Sum.inl (.inl i) : World S) = .inl (.inr ()) at he
        cases he) _).mp
    rw [hz,zero_mulVec]

end GHUX.Sector
