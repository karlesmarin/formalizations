/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralMasses
public import Formalizations.Physics.GHUX.SpectralOptimal

/-!
# Exact inversion from the ordered masses

The multiset of physical masses is defined from all the roots of the characteristic polynomial of
the matrix with scale. The order of these masses determines the signs of the powers. The two
minimal prefixes are certified, with exact examples at m = 0.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
open GHUX.RingMatrix
noncomputable section

/-- Signed sum of order k. The first Lean index is 0. -/
def signedSum (m : Fin 13 → ℝ) (k : ℕ) := ∑ i, (orient i * m i)^k

def samePowers (u v : Fin 13 → ℝ) (n : ℕ) :=
  ∀ i < n, signedSum u (i+1) = signedSum v (i+1)

namespace Parameters
variable {p q : Parameters}

/-- The absolute value of each root is taken, with its multiplicity. -/
def spectrum (p : Parameters) : Multiset ℝ :=
  p.physical.charpoly.roots.map (fun x => ‖x‖)

theorem spectrum_eq (hp : Box p) : p.spectrum = ↑(List.ofFn p.masses) := by
  rw [spectrum,physical,Weyl.scaled_roots p.hermitian (by simp : Fintype.card Site = 13),
    Multiset.map_map]
  rw [← Multiset.map_univ_val_equiv massIndex,Multiset.map_map,← Fin.univ_val_map]
  apply congrArg (fun f => Multiset.map f Finset.univ.val)
  funext i
  change ‖(p.f:ℂ) * (p.levels (massIndex i):ℂ)‖ = p.masses i
  rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,mass_abs hp]

theorem sorted (hp : Box p) : p.spectrum.sort (· ≤ ·) = List.ofFn p.masses := by
  rw [spectrum_eq hp,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
  exact (ordered_masses hp).sortedLE_ofFn

theorem power (p : Parameters) (k : ℕ) :
    (p.physical^k).trace = (signedSum p.masses k : ℂ) := by
  rw [physical,smul_pow,Matrix.trace_smul,smul_eq_mul,
    Weyl.power_sum p.hermitian (by simp : Fintype.card Site = 13),Finset.mul_sum,signedSum,
    Complex.ofReal_sum]
  change (∑ i, (p.f:ℂ)^k * (p.levels i : ℂ)^k) = _
  rw [← Equiv.sum_comp massIndex (fun i => (p.f:ℂ)^k * (p.levels i : ℂ)^k)]
  apply Finset.sum_congr rfl
  intro i _
  rw [signed_mass,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]

theorem powers_iff (p q : Parameters) (n : ℕ) :
    samePowers p.masses q.masses n ↔ Traces p.physical q.physical n := by
  simp only [samePowers,Traces,power,Complex.ofReal_inj]

theorem eleven (hp : Box p) (hq : Box q) (hs : 0 < p.s)
    (h : samePowers p.masses q.masses 11) : p = q :=
  signed_eleven hp hq hs ((powers_iff p q 11).mp h)

theorem ten (hp : Box p) (hq : Box q) (hb : 0 < p.b)
    (h : samePowers p.masses q.masses 10) : p = q :=
  signed_ten hp hq hb ((powers_iff p q 10).mp h)

theorem exact_reconstruction (hp : Box p) (hq : Box q) (hs : 0 < p.s)
    (h : p.spectrum = q.spectrum) : p = q := by
  have he := sorted hp
  rw [h,sorted hq,List.ofFn_inj] at he
  apply eleven hp hq hs
  rw [he]
  exact fun _ _ => rfl

theorem sharp_eleven :
    ∃ p q : Parameters, Box p ∧ Box q ∧ 0 < p.s ∧ 0 < q.s ∧ p.b = 0 ∧ q.b = 0 ∧
      samePowers p.masses q.masses 10 ∧ ¬samePowers p.masses q.masses 11 := by
  simp only [powers_iff]
  exact need_eleven

theorem sharp_ten :
    ∃ p q : Parameters, Box p ∧ Box q ∧ 0 < p.b ∧ 0 < q.b ∧
      samePowers p.masses q.masses 9 ∧ ¬samePowers p.masses q.masses 10 := by
  simp only [powers_iff]
  exact need_ten

end Parameters
end
end GHUX.Spectral
