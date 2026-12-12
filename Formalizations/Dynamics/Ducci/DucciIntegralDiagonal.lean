module
public import Formalizations.Dynamics.Ducci.DucciSplitBasis
public import Formalizations.Dynamics.Ducci.DucciAlignBasis
public import Formalizations.Dynamics.Ducci.DucciChangeBasis
public import Formalizations.Dynamics.Ducci.DucciMoebius
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Integral unimodular diagonalization and unconditional finite kernel counts


## Results and constructions

* `DucciIntegralDiagonal.exists_diagonal`
* `DucciIntegralDiagonal.joint_count`
* `DucciIntegralDiagonal.kernel_card`
* `DucciIntegralDiagonal.spectrum`
-/

@[expose] public section
noncomputable section
namespace DucciIntegralDiagonal
open Papers.arxiv_2502_03345 DucciTupleSmith DucciJointTheorem DucciFitting
open DucciTransientComplete DucciMoebius
open scoped Classical ArithmeticFunction.Moebius

variable {n : ℕ}

theorem exists_diagonal (A : Mat n) :
    ∃ (s : Fin n → ℤ) (U V : (Mat n)ˣ), U.val * A * V.val = Matrix.diagonal s := by
  let f := Matrix.toLin' A
  obtain ⟨r, sn⟩ := (LinearMap.range f).smithNormalForm (Pi.basisFun ℤ (Fin n))
  obtain ⟨k, B, hl, hr⟩ := DucciSplitBasis.exists_basis f sn.bN
  obtain ⟨b, s, h⟩ := DucciAlignBasis.align f sn B hl hr
  exact ⟨s, DucciChangeBasis.diagonalize A b sn.bM s h⟩

def entries (A : Mat n) : Fin n → ℤ := (exists_diagonal A).choose

def count (m : ℕ) (A : Mat n) : ℕ := smithProduct m (entries A)

variable (m : ℕ) [NeZero m]

theorem joint_count (hn : 0 < n) (e : ℕ) (b : ℤ) :
    Nat.card {x : X m n // map^[e] x = shiftZPow b x} =
      count m (D n ^ e - H n ^ (b % (n : ℤ)).toNat) := by
  obtain ⟨U, V, h⟩ := (exists_diagonal (D n ^ e - H n ^ (b % (n : ℤ)).toNat)).choose_spec
  exact integer_shift_count (NeZero.pos m) hn e b _ U V h

theorem kernel_card (n t : ℕ) :
    Nat.card {x : X m n // map^[t] x = 0} = count m (D n ^ t) := by
  obtain ⟨U, V, h⟩ := (exists_diagonal (D n ^ t)).choose_spec
  exact kernel_count (NeZero.pos m) t _ U V h

def q (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => count m (D n ^ (t+1)) - count m (D n ^ t)

theorem spectrum (n t d : ℕ) (hd : 0 < d) :
    (Nat.card {x : X m n // len x = t ∧ per x = d} : ℤ) =
      (q m n t : ℤ) * ∑ z ∈ d.divisorsAntidiagonal, μ z.1 * (count m (D n ^ z.2 - 1) : ℤ) := by
  have hq : kernelDiff m n t = q m n t := by
    cases t with
    | zero => rfl
    | succ t => rw [kernelDiff, q, kernel_card, kernel_card]
  rw [transient, Nat.cast_mul, hq]
  exact congrArg (fun y : ℤ => (q m n t : ℤ) * y)
    (smith_moebius m n d hd (fun e => entries (D n ^ e - 1))
      (fun e _ => (exists_diagonal _).choose_spec))

end DucciIntegralDiagonal
