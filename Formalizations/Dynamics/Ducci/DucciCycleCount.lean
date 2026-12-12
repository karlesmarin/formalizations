module
public import Formalizations.Dynamics.Ducci.DucciIntegralDiagonal

/-!
# Exact cycle counts up to rotation by the Smith–Möbius formula


## Results and constructions

* `DucciCycleCount.fiber`
* `DucciCycleCount.points`
* `DucciCycleCount.period`
* `DucciCycleCount.invariant`
* `DucciCycleCount.smith_cycles`
-/

@[expose] public section
noncomputable section
namespace DucciCycleCount
open Function
open scoped Classical ArithmeticFunction.Moebius

variable {α β : Type} (f : α → α) (d : ℕ)

abbrev Points := {x : α // minimalPeriod f x = d}

def Cycles : Set (Cycle α) := Set.range (fun x : Points f d => periodicOrbit f x.val)

def orbit (x : Points f d) : Cycles f d := ⟨periodicOrbit f x.val, x, rfl⟩

def number := Nat.card (Cycles f d)

theorem fiber (hd : 0 < d) (y : Cycles f d) :
    Nat.card {z : Points f d // orbit f d z = y} = d := by
  obtain ⟨c, x, rfl⟩ := y
  have hx : x.val ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [x.property]; exact hd)
  let step : Fin d → Points f d := fun j =>
    ⟨f^[j.val] x.val, (minimalPeriod_apply_iterate hx j.val).trans x.property⟩
  let act : Fin d → {z : Points f d // orbit f d z = ⟨periodicOrbit f x.val, x, rfl⟩} :=
    fun j => ⟨step j, Subtype.ext (periodicOrbit_apply_iterate_eq hx j.val)⟩
  have bij : Bijective act := by
    constructor
    · intro i j h
      have eq : f^[i.val] x.val = f^[j.val] x.val :=
        congrArg (fun z => z.val.val) h
      apply Fin.ext
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by rw [x.property]; exact i.isLt) (by rw [x.property]; exact j.isLt)).mp eq
    · rintro ⟨z, hz⟩
      have hp : z.val ∈ periodicPts f :=
        minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [z.property]; exact hd)
      have eq : periodicOrbit f z.val = periodicOrbit f x.val := congrArg Subtype.val hz
      have hm : z.val ∈ periodicOrbit f x.val := eq ▸ self_mem_periodicOrbit hp
      obtain ⟨k, hk⟩ := (mem_periodicOrbit_iff hx).mp hm
      refine ⟨⟨k % d, Nat.mod_lt k hd⟩, Subtype.ext (Subtype.ext ?_)⟩
      change f^[k % d] x.val = z.val
      exact (congrArg (fun r : ℕ => f^[k % r] x.val) x.property.symm).trans
        (iterate_mod_minimalPeriod_eq.trans hk)
  exact (Nat.card_congr (Equiv.ofBijective act bij).symm).trans (Nat.card_fin d)

theorem points [Finite α] (hd : 0 < d) :
    Nat.card (Points f d) = d * number f d := by
  have h : (Cycles f d).Finite := Set.finite_range _
  let : Fintype (Cycles f d) := h.fintype
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (orbit f d)), Nat.card_sigma]
  simp only [fiber f d hd, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.mul_comm, number, Nat.card_eq_fintype_card]

theorem period {g : β → β} (e : α ≃ β) (h : Semiconj e f g) (x : α) :
    minimalPeriod f x = minimalPeriod g (e x) := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro r
  change f^[r] x = x ↔ g^[r] (e x) = e x
  rw [← h.iterate_right r x, e.injective.eq_iff]

theorem invariant [Finite α] [Finite β] (hd : 0 < d)
    {g : β → β} (e : α ≃ β) (h : Semiconj e f g) :
    number f d = number g d := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [← points f d hd, ← points g d hd]
  exact Nat.card_congr (Equiv.subtypeEquiv e fun x => by rw [period f e h x])

open Papers.arxiv_2502_03345 DucciFitting DucciMoebius
open DucciTupleSmith DucciIntegralDiagonal DucciTransientComplete

theorem smith_cycles (m n d : ℕ) [NeZero m] (hd : 0 < d) :
    (d : ℤ) * number (p (m := m) (n := n)) d =
      ∑ z ∈ d.divisorsAntidiagonal, μ z.1 * (count m (D n ^ z.2 - 1) : ℤ) := by
  rw [← Nat.cast_mul, ← points _ d hd]
  exact smith_moebius m n d hd (fun t => entries (D n ^ t - 1))
    (fun _ _ => (exists_diagonal _).choose_spec)

end DucciCycleCount
