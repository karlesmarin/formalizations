module
public import Formalizations.Dynamics.Ducci.DucciLFSR
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# The binary register at length six, its 16 states, cycles and zeta function


## Results and constructions

* `DucciBinarySix.read_write`
* `DucciBinarySix.write_next`
* `DucciBinarySix.sixth`
* `DucciBinarySix.after_two`
* `DucciBinarySix.fifth`
* `DucciBinarySix.counts`
* `DucciBinarySix.to_bits`
* `DucciBinarySix.from_bits`
* `DucciBinarySix.same`
* `DucciBinarySix.figure`
* `DucciBinarySix.labels`
* `DucciBinarySix.transfer`
* `DucciBinarySix.least_correct`
* `DucciBinarySix.exacts`
* `DucciBinarySix.exact_eq`
* `DucciBinarySix.cycles`
* `DucciBinarySix.coefficients_step`
* `DucciBinarySix.coefficients_injective`
* `DucciBinarySix.register_cycles`
* `DucciBinarySix.zeta`
* `DucciBinarySix.finite_smith`
* `DucciBinarySix.covers`
* `DucciBinarySix.decode`
* `DucciBinarySix.polynomialModel`
-/

@[expose] public section
namespace DucciBinarySix
open Papers.arxiv_2502_03345 DucciCycleCount
open DucciFitting hiding X
open Function
abbrev F := ZMod 2
abbrev Word := F × F × F × F
abbrev Tuple := Fin 6 → F
abbrev K := ↥(cycleSubgroup 2 6)

def reg (w : Word) : Word :=
  (w.2.1, w.2.2.1, w.2.2.2, w.1 + w.2.2.1)

def read (v : Tuple) : Word :=
  (v 0, map v 0, map^[2] v 0, map^[3] v 0)

def pack (a b c d : F) : Tuple := ![a, b, c, d, a + c, b + d]

def write (w : Word) : Tuple :=
  pack w.1 (w.2.1 + w.1) (w.2.2.1 + w.1)
    (w.1 + w.2.1 + w.2.2.1 + w.2.2.2)

theorem read_write : ∀ w : Word, read (write w) = w := by decide
theorem write_next : ∀ w : Word, map (write w) = write (reg w) := by decide
theorem sixth : ∀ w : Word, reg^[6] w = w := by decide

theorem after_two : ∀ v : Tuple, write (read (map^[2] v)) = map^[2] v := by
  decide

theorem fifth :
    ∀ w : Word, (reg^[4] w).1 = (reg^[2] w).1 + w.1 := by decide

def countFixed (k : ℕ) := (Finset.univ.filter fun w : Word => reg^[k] w = w).card
theorem counts : (countFixed 1, countFixed 2, countFixed 3, countFixed 6) =
    (1, 1, 4, 16) := by decide

def companion (w : Word) : Word :=
  (w.2.2.2, w.1, w.2.1 + w.2.2.2, w.2.2.1)

def bits (w : Word) : Word :=
  (w.1, w.2.2.2, w.2.2.1, w.2.1 + w.2.2.2)

def inverseBits (w : Word) : Word :=
  (w.1, w.2.1 + w.2.2.2, w.2.2.1, w.2.1)

theorem to_bits : ∀ w : Word, bits (inverseBits w) = w := by decide
theorem from_bits : ∀ w : Word, inverseBits (bits w) = w := by decide
theorem same : ∀ w : Word, bits (companion w) = reg (bits w) := by decide

def code (w : Word) : ℕ :=
  w.1.val + 2 * w.2.1.val + 4 * w.2.2.1.val + 8 * w.2.2.2.val

def arrows : List (ℕ × ℕ) :=
  [(0,0), (7,14), (14,9), (9,7), (1,2), (2,4), (4,8), (8,5), (5,10), (10,1),
   (3,6), (6,12), (12,13), (13,15), (15,11), (11,3)]

theorem figure : ∀ w : Word, (code w, code (companion w)) ∈ arrows := by decide
theorem labels : ∀ w u : Word, code w = code u → w = u := by decide

def decode : Word ≃ K where
  toFun w := ⟨write w, (mem_cycleSubgroup_iff_mem_cycle_self _).mpr
    ((mem_cycle_self_iff_exists_pos_iterate_eq _).mpr ⟨6, by decide, by
      have h : Semiconj write reg map := fun y => (write_next y).symm
      exact (h.iterate_right 6 w).symm.trans (congrArg write (sixth w))⟩)⟩
  invFun v := read v.val
  left_inv := read_write
  right_inv v := by
    obtain ⟨u, rfl⟩ := (bijective (m := 2) (n := 6)).surjective v
    obtain ⟨w, rfl⟩ := (bijective (m := 2) (n := 6)).surjective u
    exact Subtype.ext (after_two w.val)

theorem transfer : Semiconj decode reg p :=
  fun w => Subtype.ext (write_next w).symm

def least (w : Word) : ℕ :=
  if reg w = w then 1 else if reg^[3] w = w then 3 else 6

theorem least_correct (w : Word) : minimalPeriod reg w = least w := by
  have div : minimalPeriod reg w ∈ (6 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨isPeriodicPt_iff_minimalPeriod_dvd.mp (sixth w), by decide⟩
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide] at div
  have one : reg w = w ↔ minimalPeriod reg w ∣ 1 :=
    isPeriodicPt_iff_minimalPeriod_dvd (n := 1) (f := reg) (x := w)
  have three : reg^[3] w = w ↔ minimalPeriod reg w ∣ 3 :=
    isPeriodicPt_iff_minimalPeriod_dvd
  have two : minimalPeriod reg w ≠ 2 := by
    have same2 : ∀ u : Word, reg^[2] u = u → reg u = u := by decide
    intro h
    have h2 : reg^[2] w = w := isPeriodicPt_iff_minimalPeriod_dvd.mpr (by rw [h])
    have h1 := one.mp (same2 _ h2)
    rw [h] at h1
    contradiction
  simp only [Finset.mem_insert, Finset.mem_singleton] at div
  unfold least
  simp only [one, three]
  rcases div with h|h|h|h <;> first | exact (two h).elim | rw [h]; decide

def countExact (d : ℕ) := (Finset.univ.filter fun w : Word => least w = d).card
theorem exacts : (countExact 1, countExact 2, countExact 3, countExact 6) =
    (1, 0, 3, 12) := by decide

theorem exact_eq (d : ℕ) (hd : 0 < d) :
    countExact d = d * number (p (m := 2) (n := 6)) d := by
  rw [← invariant reg d hd decode transfer, ← points reg d hd]
  rw [countExact, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun w => by
    simp [least_correct])

theorem cycles (d : ℕ) (hd : 0 < d) :
    number (p (m := 2) (n := 6)) d =
      (if d = 1 ∨ d = 3 then 1 else if d = 6 then 2 else 0) := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [← exact_eq d hd]
  by_cases a : d = 1
  · subst d; decide
  by_cases b : d = 3
  · subst d; decide
  by_cases c : d = 6
  · subst d; decide
  have hn : ∀ w, least w ≠ d := by
    intro w
    unfold least
    split_ifs <;> omega
  simp [countExact, a, b, c, hn]

noncomputable section
open Polynomial hiding map

def poly (w : Word) : DucciLFSR.Poly 2 :=
  C w.1 + C w.2.1 * X + C w.2.2.1 * X^2 + C w.2.2.2 * X^3

def coefficients (w : Word) : DucciLFSR.Register 2 6 :=
  AdjoinRoot.mk (DucciLFSR.feedback 2 6) (poly w)

theorem coefficients_step (w : Word) :
    coefficients (companion w) = DucciLFSR.step (coefficients w) := by
  rw [DucciLFSR.step, coefficients, coefficients, ← AdjoinRoot.mk_X, ← map_mul,
      AdjoinRoot.mk_eq_mk, DucciLFSR.six_two.2]
  refine ⟨C w.2.2.2, ?_⟩
  have two : (2 : DucciLFSR.Poly 2) = 0 := by
    simpa only [map_ofNat, _root_.map_zero] using
      congrArg (C : ZMod 2 →+* DucciLFSR.Poly 2) (show (2 : ZMod 2) = 0 by decide)
  unfold poly companion
  rw [_root_.map_add]
  calc
    _ = (X ^ 4 + X ^ 2 + 1) * C w.2.2.2 - 2 * C w.2.2.2 * X^4 := by ring
    _ = _ := by rw [two, zero_mul, zero_mul, sub_zero]

theorem coefficients_injective : Injective coefficients := by
  intro w u e
  have low (v : Word) : (poly v).natDegree ≤ 3 := by
    unfold poly
    compute_degree!
  rw [coefficients, coefficients, AdjoinRoot.mk_eq_mk, DucciLFSR.six_two.2] at e
  have he : poly w = poly u := by
    by_contra hn
    have le := natDegree_le_of_dvd e (sub_ne_zero.mpr hn)
    have ne : (X^4 + X^2 + 1 : DucciLFSR.Poly 2).natDegree = 4 := by compute_degree!
    have hi := natDegree_sub_le (poly w) (poly u)
    exact (by decide : ¬4 ≤ 3) (by rw [← ne]; exact le.trans (hi.trans (max_le (low _) (low _))))
  have h (i : ℕ) := congrArg (fun f : DucciLFSR.Poly 2 => f.coeff i) he
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp only [poly, coeff_add] at a b c d
  simp [coeff_C_mul, coeff_X, coeff_X_pow, coeff_C] at a b c d
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

def polynomialModel : Word ≃ DucciLFSR.Register 2 6 :=
  Equiv.ofBijective coefficients (by
    have : Finite (DucciLFSR.Register 2 6) :=
      Finite.of_injective _ (DucciLFSR.injective (p := 2) (n := 6))
    apply coefficients_injective.bijective_of_nat_card_le
    rw [DucciLFSR.register_card, DucciLFSR.six_two.1, Nat.card_eq_fintype_card]
    decide)

theorem register_cycles (d : ℕ) (hd : 0 < d) :
    number (DucciLFSR.step (p := 2) (n := 6)) d =
      (if d = 1 ∨ d = 3 then 1 else if d = 6 then 2 else 0) := by
  rw [DucciLFSR.cycles 2 6 d hd, cycles d hd]

theorem zeta {R : Type} [Field R] (z : R) (n : ℕ) (hn : 6 ≤ n) :
    (∏ d ∈ Finset.Icc 1 n, ((1 - z^d)⁻¹) ^
      number (DucciLFSR.step (p := 2) (n := 6)) d) =
      (1-z)⁻¹ * (1-z^3)⁻¹ * ((1-z^6)⁻¹)^2 := by
  let f (d : ℕ) := ((1-z^d)⁻¹) ^ number (DucciLFSR.step (p := 2) (n := 6)) d
  have h : ({1, 3, 6} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  change (∏ d ∈ Finset.Icc 1 n, f d) = _
  rw [← Finset.prod_subset h (f := f) (by
    intro d dh hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    simp [f, register_cycles d (Finset.mem_Icc.mp dh).1, show d ≠ 1 by omega,
      show d ≠ 3 by omega, show d ≠ 6 by omega])]
  simp [f, register_cycles, mul_assoc, mul_comm]

def labelModel : Word ≃ Word := ⟨bits, inverseBits, from_bits, to_bits⟩

theorem finite_smith (d : ℕ) (hd : 0 < d) :
    countFixed d = DucciIntegralDiagonal.count 2 (DucciTupleSmith.D 6 ^ d - 1) := by
  have hc : Semiconj polynomialModel companion DucciLFSR.step := coefficients_step
  have hb : Semiconj labelModel companion reg := same
  have eq : countFixed d = Nat.card {u : DucciLFSR.Register 2 6 //
        DucciLFSR.step^[d] u = u} := by
    rw [countFixed, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    symm
    rw [← Nat.card_congr (Equiv.subtypeEquiv polynomialModel (p := fun u => companion^[d] u = u)
        (q := fun u => DucciLFSR.step^[d] u = u)
        (fun u => by rw [← hc.iterate_right d u, polynomialModel.injective.eq_iff]))]
    exact Nat.card_congr (Equiv.subtypeEquiv labelModel fun w => by
      rw [← hb.iterate_right d w, labelModel.injective.eq_iff])
  rw [eq]
  obtain ⟨U, V, h⟩ := (DucciIntegralDiagonal.exists_diagonal
    (DucciTupleSmith.D 6 ^ d - 1)).choose_spec
  exact DucciLFSR.smith hd _ U V h

theorem covers : ∀ i : Fin 16, ∃ w : Word, code w = i.val := by decide
end
end DucciBinarySix
