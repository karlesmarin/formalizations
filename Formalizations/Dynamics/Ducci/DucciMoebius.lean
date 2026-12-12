module
public import Formalizations.Dynamics.Ducci.DucciIntrinsic
public import Formalizations.Dynamics.Ducci.DucciKernelDiff
public import Formalizations.Dynamics.Ducci.DucciTupleSmith
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius inversion for exact periods and joint transient counts


## Results and constructions

* `DucciMoebius.divisor_sum`
* `DucciMoebius.exact_period`
* `DucciMoebius.smith_moebius`
* `DucciMoebius.transient`
* `DucciMoebius.transient_moebius`
-/

@[expose] public section
noncomputable section
namespace DucciMoebius
open Papers.arxiv_2502_03345 DucciFitting DucciTransientComplete DucciTupleSmith
open scoped Classical ArithmeticFunction.Moebius

variable (m n : ℕ) [NeZero m]

def fixedCount (e : ℕ) := Nat.card {x : X m n // map^[e] x = x}

theorem divisor_sum (e : ℕ) (he : 0 < e) :
    ∑ d ∈ e.divisors, C (cycleSubgroup m n) p d = fixedCount m n e := by
  let K := cycleSubgroup m n
  let g : K → ℕ := Function.minimalPeriod p
  have eq : ∀ d, C K p d = (Finset.univ.filter fun k : K => g k = d).card := by
    intro d
    unfold C ExactPeriod
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ∑ d ∈ e.divisors, C K p d = _
  simp_rw [eq]
  rw [Finset.sum_card_fiberwise_eq_card_filter, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  have iffFix (k : K) : g k ∈ e.divisors ↔ map^[e] k.val = k.val := by
    rw [Nat.mem_divisors, and_iff_left he.ne']
    change Function.minimalPeriod p k ∣ e ↔ _
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    change p^[e] k = k ↔ _
    rw [Subtype.ext_iff, DucciIntrinsic.p_iterate_val]
  unfold fixedCount
  apply Nat.card_congr
  exact {
    toFun := fun k => ⟨k.val.val, (iffFix k.val).mp k.property⟩
    invFun := fun x =>
      let k : K := ⟨x.val, (mem_cycleSubgroup_iff_mem_cycle_self _).mpr
        ((mem_cycle_self_iff_exists_pos_iterate_eq _).mpr ⟨e, he, x.property⟩)⟩
      ⟨k, (iffFix k).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem exact_period (d : ℕ) (hd : 0 < d) :
    (C (cycleSubgroup m n) p d : ℤ) =
      ∑ z ∈ d.divisorsAntidiagonal, μ z.1 * (fixedCount m n z.2 : ℤ) := by
  symm
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (C (cycleSubgroup m n) p i : ℤ))
    (g := fun i => (fixedCount m n i : ℤ))).mp _ d hd
  intro e he
  rw [← divisor_sum m n e he, Nat.cast_sum]

theorem smith_moebius (d : ℕ) (hd : 0 < d) (s : ℕ → Fin n → ℤ)
    (diag : ∀ e ∈ d.divisors, ∃ U V : (Mat n)ˣ,
      U.val * (D n ^ e - 1) * V.val = Matrix.diagonal (s e)) :
    (C (cycleSubgroup m n) p d : ℤ) =
      ∑ z ∈ d.divisorsAntidiagonal, μ z.1 * (DucciJointTheorem.smithProduct m (s z.2) : ℤ) := by
  rw [exact_period m n d hd]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨U, V, h⟩ := diag z.2 (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have hc := tuple_count (NeZero.pos m) z.2 0 (s z.2) U V (by simpa using h)
  change μ z.1 * (Nat.card {x : X m n // map^[z.2] x = x} : ℤ) = _
  simp only [Function.iterate_zero_apply] at hc
  rw [hc]
  rfl

def kernelDiff : ℕ → ℕ
  | 0 => 1
  | t + 1 => Nat.card {x : X m n // map^[t+1] x = 0} -
      Nat.card {x : X m n // map^[t] x = 0}

theorem transient (t d : ℕ) :
    Nat.card {x : X m n // len x = t ∧ per x = d} =
      kernelDiff m n t * C (cycleSubgroup m n) p d := by
  rw [DucciIntrinsic.spectrum]
  cases t with
  | zero => rw [DucciKernelDiff.Q_zero, kernelDiff]
  | succ t => rw [DucciKernelDiff.Q_succ, kernelDiff]

theorem transient_moebius (t d : ℕ) (hd : 0 < d) :
    (Nat.card {x : X m n // len x = t ∧ per x = d} : ℤ) =
      (kernelDiff m n t : ℤ) *
        ∑ z ∈ d.divisorsAntidiagonal, μ z.1 * (fixedCount m n z.2 : ℤ) := by
  rw [transient, Nat.cast_mul, exact_period m n d hd]

end DucciMoebius
