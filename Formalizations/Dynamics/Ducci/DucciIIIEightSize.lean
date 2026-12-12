module
public import Formalizations.Dynamics.Ducci.DucciIIIDyadic

/-!
# Reading the length-eight shift count from two dyadic valuations


## Results and constructions

* `DucciIIIEightSize.peak_eq`
* `DucciIIIEightSize.peak_root`
* `DucciIIIEightSize.data`
* `DucciIIIEightSize.output`
* `DucciIIIEightSize.table`
-/

@[expose] public section
noncomputable section
namespace DucciIIIEightSize
open DucciIIIEight DucciRadical DucciReversal
open scoped Classical

def r (p : ℕ) := (orderOf (2 : ZMod p)).factorization 2

def peak (p : ℕ) : ℕ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    (orderOf (W p)).factorization 2
  else 0

def box (i j p : ℕ) : Prop := r p ≤ i ∧ peak p ≤ j

variable {p : ℕ} [Fact p.Prime]

theorem peak_eq : peak p = (orderOf (W p)).factorization 2 := by
  rw [peak, dite_eq_left (Fact.out : p.Prime)]

theorem peak_root (hp : p ≠ 2) {F : Type*} [Field F] [CharP F p] {v : F} (hv : v^2 = 2) :
    peak p = max (r p) ((orderOf (2+v)).factorization 2) := by
  obtain ⟨z,hz,ht⟩ := exists_trace hp hv
  let f := algebraMap F (AlgebraicClosure F)
  have he : orderOf (plus z) = orderOf (2+v) := by
    have h : orderOf (f (2+v)) = orderOf (2+v) :=
      orderOf_injective f.toMonoidHom f.injective _
    rw [map_add, map_ofNat, show f v = z + z⁻¹ from ht] at h
    exact h
  rw [peak_eq, ← he]
  exact (valuations hp hz 2).2.1

theorem data (hp : p ≠ 2) :
    r p ≤ peak p ∧ (Even (orderOf (W p)) ∧ W p ^ (orderOf (W p)/2) = H p 8 ^ 4 ↔
      r p < peak p) := by
  have hh : NeZero ((8 : ℕ) : ZMod p) :=
    ⟨((ZMod.isUnit_iff_coprime 8 p).mpr (cop hp).symm).ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) 8
  have he := exceptional hp hz
  have ho := valuations hp hz 2
  dsimp only at he ho
  rw [peak_eq, r, he]
  omega

theorem output (hp : p ≠ 2) :
    (B p 8).ncard = 2^(if r p < peak p then
      if peak p = 3 then 0 else 3 - min 3 (peak p) + 1
      else 3 - peak p) := by
  have h8 : (B p 8).ncard ∣ 2^3 := by
    rw [DucciIIISize.even (by decide : 3 ≤ 8) (cop hp) (by decide)]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 8 _)
  have hv := DucciIIIDyadic.valuation (by decide : 3 ≤ 8) (cop hp) (by decide)
  change (B p 8).ncard.factorization 2 =
    (if Even (orderOf (W p)) ∧ W p ^ (orderOf (W p)/2) = H p 8 ^ 4 then
      if (orderOf (W p)).factorization 2 = Nat.factorization 8 2 then 0
      else Nat.factorization 8 2 - min (Nat.factorization 8 2) ((orderOf (W p)).factorization 2) + 1
      else Nat.factorization 8 2 - (orderOf (W p)).factorization 2) at hv
  simp only [(data hp).2, ← peak_eq, show Nat.factorization 8 2 = 3 from
    Nat.factorization_pow_self (n := 3) Nat.prime_two] at hv
  rw [← hv]
  obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h8
  rw [he, Nat.factorization_pow_self Nat.prime_two]

theorem table (hp : p ≠ 2) :
    ((B p 8).ncard = 8 ↔ box 0 1 p) ∧
    ((B p 8).ncard = 4 ↔ box 1 2 p ∧ ¬ box 0 1 p) ∧
    ((B p 8).ncard = 2 ↔ (box 2 2 p ∧ ¬ box 1 2 p) ∨ (4 ≤ peak p ∧ r p < peak p)) ∧
    ((B p 8).ncard = 1 ∨ (B p 8).ncard = 2 ∨ (B p 8).ncard = 4 ∨ (B p 8).ncard = 8) := by
  have hr := (data hp).1
  rw [output hp]
  unfold box
  split_ifs with h h'
  · norm_num
    omega
  · have hs : 3 - min 3 (peak p) + 1 = 1 ∨ 3 - min 3 (peak p) + 1 = 2 ∨
        3 - min 3 (peak p) + 1 = 3 := by omega
    rcases hs with he | he | he <;> rw [he] <;> norm_num <;> omega
  · have hs : 3 - peak p = 0 ∨ 3 - peak p = 1 ∨ 3 - peak p = 2 ∨ 3 - peak p = 3 := by omega
    rcases hs with he | he | he | he <;> rw [he] <;> norm_num <;> omega

end DucciIIIEightSize
