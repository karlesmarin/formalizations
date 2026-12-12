module
public import Formalizations.Dynamics.Ducci.DucciTorus
public import Formalizations.Dynamics.Ducci.DucciBinarySix

/-!
# Matching cycle counts on torus torsion and in the prime-field companion register


## Results and constructions

* `DucciConnections.conjugacy`
* `DucciConnections.ambient_period`
* `DucciConnections.toral_cycles`
* `DucciConnections.common`
* `DucciConnections.register`
* `DucciConnections.six`
-/

@[expose] public section
noncomputable section
namespace DucciConnections
open Papers.arxiv_2502_03345 DucciFitting DucciCycleCount DucciTorus
open Function
open scoped ArithmeticFunction.Moebius

abbrev Grid (m n : ℕ) := ↥(AddSubgroup.torsionBy (Torus n) m)

def step {m n : ℕ} [NeZero m] (z : Grid m n) : Grid m n :=
  ⟨map z.val, by
    obtain ⟨x, e⟩ := (embed_iff (m := m) z.val).mpr
      (AddSubgroup.torsionBy.nsmul_iff.mp z.property)
    exact AddSubgroup.torsionBy.nsmul_iff.mpr ((embed_iff _).mp
      ⟨map x, (embed_map x).trans (congrArg map e)⟩)⟩

theorem conjugacy (m n : ℕ) [NeZero m] :
    Semiconj (torsionEquiv m n) map step :=
  fun x => Subtype.ext (embed_map x)

theorem ambient_period (m n : ℕ) [NeZero m] (z : Grid m n) :
    minimalPeriod step z = minimalPeriod map z.val := by
  obtain ⟨v, rfl⟩ := (torsionEquiv m n).surjective z
  exact (period map (torsionEquiv m n).toEquiv (conjugacy m n) v).symm.trans
    (embed_period v).symm

theorem toral_cycles (m n d : ℕ) [NeZero m] (hd : 0 < d) :
    (d : ℤ) * number (step (m := m) (n := n)) d =
      ∑ z ∈ d.divisorsAntidiagonal, μ z.1 *
        (DucciIntegralDiagonal.count m (DucciTupleSmith.D n ^ z.2 - 1) : ℤ) := by
  have : Finite (Grid m n) := Finite.of_equiv _ (torsionEquiv m n).toEquiv
  rw [← Nat.cast_mul, ← points _ d hd, ← exact_period m n d hd]
  congr 1
  apply Nat.card_congr
  exact {
    toFun := fun z => ⟨z.val.val, AddSubgroup.torsionBy.nsmul_iff.mp z.val.property,
      (ambient_period m n z.val).symm.trans z.property⟩
    invFun := fun z =>
      let y : Grid m n := ⟨z.val, AddSubgroup.torsionBy.nsmul_iff.mpr z.property.1⟩
      ⟨y, (ambient_period m n y).trans z.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem common (m n d : ℕ) [NeZero m] (hd : 0 < d) :
    number (step (m := m) (n := n)) d = number (p (m := m) (n := n)) d := by
  have eq := (toral_cycles m n d hd).trans (smith_cycles m n d hd).symm
  exact Nat.eq_of_mul_eq_mul_left hd (by exact_mod_cast eq)

theorem register (p n d : ℕ) [Fact p.Prime] [NeZero n] (hd : 0 < d) :
    number (step (m := p) (n := n)) d = number (DucciLFSR.step (p := p) (n := n)) d :=
  (common p n d hd).trans (DucciLFSR.cycles p n d hd).symm

theorem six (d : ℕ) (hd : 0 < d) :
    number (step (m := 2) (n := 6)) d =
      (if d = 1 ∨ d = 3 then 1 else if d = 6 then 2 else 0) :=
  (common 2 6 d hd).trans (DucciBinarySix.cycles d hd)
end DucciConnections
