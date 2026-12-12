module
public import Formalizations.Dynamics.Ducci.DucciAnnihilator
public import Formalizations.Dynamics.Ducci.DucciCycleCount
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# Conjugacy of the periodic part over a prime field with a linear feedback shift register


## Results and constructions

* `DucciLFSR.shift_monic`
* `DucciLFSR.shift_factor`
* `DucciLFSR.Q_eval`
* `DucciLFSR.factor`
* `DucciLFSR.feedback_zero`
* `DucciLFSR.Q_monic`
* `DucciLFSR.feedback_monic`
* `DucciLFSR.ambient_monic`
* `DucciLFSR.ambient_degree`
* `DucciLFSR.ambient_ne`
* `DucciLFSR.raw_apply`
* `DucciLFSR.D_sub_one`
* `DucciLFSR.raw_X`
* `DucciLFSR.raw_pow`
* `DucciLFSR.raw_surjective`
* `DucciLFSR.raw_ambient`
* `DucciLFSR.full_mk`
* `DucciLFSR.full_bijective`
* `DucciLFSR.raw_eq`
* `DucciLFSR.feedback_coprime`
* `DucciLFSR.feedback_dvd`
* `DucciLFSR.cycle_iff`
* `DucciLFSR.decode_mk`
* `DucciLFSR.injective`
* `DucciLFSR.image`
* `DucciLFSR.transition`
* `DucciLFSR.conjugacy`
* `DucciLFSR.iterate`
* `DucciLFSR.fixed_iff`
* `DucciLFSR.period`
* `DucciLFSR.exact_count`
* `DucciLFSR.mul_powers`
* `DucciLFSR.rotate`
* `DucciLFSR.joint_iff`
* `DucciLFSR.joint_count`
* `DucciLFSR.fixed_count`
* `DucciLFSR.smith`
* `DucciLFSR.nil_length`
* `DucciLFSR.register_card`
* `DucciLFSR.feedback_unique`
* `DucciLFSR.six_two`
* `DucciLFSR.basis_apply`
* `DucciLFSR.step_next`
* `DucciLFSR.step_last`
* `DucciLFSR.root_period`
* `DucciLFSR.root_unit`
* `DucciLFSR.step_bijective`
* `DucciLFSR.variable_identity`
* `DucciLFSR.cycles`
* `DucciLFSR.smith_moebius`
* `DucciLFSR.changeVariable`
-/

@[expose] public section
noncomputable section
namespace DucciLFSR
open Polynomial hiding map
open Papers.arxiv_2502_03345

variable {p n : ℕ} [Fact p.Prime] [NeZero n]

abbrev Poly (p : ℕ) := Polynomial (ZMod p)
abbrev Tuple (p n : ℕ) := Fin n → ZMod p

/-- Only the complete primary factor at −1 is removed from the shift polynomial. -/
def k (p n : ℕ) := rootMultiplicity (-1 : ZMod p) (X^n - 1)
def Q (p n : ℕ) : Poly p :=
  (X^n - 1) /ₘ (X - C (-1 : ZMod p)) ^ k p n

/-- Characteristic polynomial of the companion register in the variable T = 1 + X. -/
def feedback (p n : ℕ) : Poly p := (Q p n).comp (X - 1)
def ambient (p n : ℕ) : Poly p := (X - 1)^n - 1

theorem shift_monic : Monic (X^n - 1 : Poly p) := by
  simpa using monic_X_pow_sub_C (1 : ZMod p) (NeZero.ne n)

omit [NeZero n] in
theorem shift_factor : (X + 1)^k p n * Q p n = (X^n - 1 : Poly p) := by
  simpa only [k, Q, _root_.map_neg, map_one, sub_neg_eq_add] using
    pow_mul_divByMonic_rootMultiplicity_eq (X^n - 1 : Poly p) (-1)

theorem Q_eval : (Q p n).eval (-1) ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero (-1) shift_monic.ne_zero

omit [NeZero n] in
theorem factor : X ^ k p n * feedback p n = ambient p n := by
  have h := congrArg (fun f : Poly p => f.comp (X - 1)) (shift_factor (p := p) (n := n))
  simpa only [feedback, ambient, mul_comp, pow_comp, add_comp, X_comp, one_comp,
    sub_comp, sub_add_cancel] using h

theorem feedback_zero : (feedback p n).eval 0 ≠ 0 := by
  simpa only [feedback, eval_comp, eval_sub, eval_X, eval_one, zero_sub] using
    Q_eval (p := p) (n := n)

theorem Q_monic : (Q p n).Monic := by
  apply Monic.of_mul_monic_left ((monic_X_add_C (1 : ZMod p)).pow (k p n))
  rw [map_one, shift_factor]
  exact shift_monic

theorem feedback_monic : (feedback p n).Monic := by
  have h : (X - 1 : Poly p).Monic := by simpa using monic_X_sub_C (1 : ZMod p)
  apply Q_monic.comp h
  have he : (X - 1 : Poly p).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ZMod p)
  rw [he]
  exact one_ne_zero

theorem ambient_monic : (ambient p n).Monic := by
  rw [← factor]
  exact (monic_X.pow _).mul feedback_monic

omit [NeZero n] in
theorem ambient_degree : (ambient p n).natDegree = n := by
  have h : (X^n - 1 : Poly p).natDegree = n := by
    rw [← map_one (C : ZMod p →+* Poly p), natDegree_X_pow_sub_C]
  have he : (X - 1 : Poly p).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ZMod p)
  have hf : (X^n - 1 : Poly p).comp (X-1) = ambient p n := by simp [ambient]
  rw [← hf, natDegree_comp, he, mul_one, h]

theorem ambient_ne : ambient p n ≠ 0 := by
  intro h
  have hd := ambient_degree (p := p) (n := n)
  rw [h, natDegree_zero] at hd
  exact NeZero.ne n hd.symm

def D (p n : ℕ) : Module.End (ZMod p) (Tuple p n) := mapLinear

/-- Polynomial evaluation at D, acting on the last coordinate vector. -/
def raw (p n : ℕ) : Poly p →ₗ[ZMod p] Tuple p n :=
  (LinearMap.applyₗ (R := ZMod p) (M₂ := Tuple p n) (basicTuple p n)).comp
    (aeval (R := ZMod p) (D p n)).toLinearMap

section
omit [NeZero n]

theorem raw_apply (g : Poly p) :
    raw p n g = aeval (D p n) g (basicTuple p n) := rfl

theorem D_sub_one : D p n - 1 = DucciAnnihilator.S p n := by
  apply LinearMap.ext
  intro x
  funext i
  change x i + shift x i - x i = shift x i
  exact add_sub_cancel_left _ _

theorem raw_X (g : Poly p) : raw p n (X*g) = map (raw p n g) := by
  rw [raw_apply, map_mul, aeval_X]
  rfl

theorem raw_pow (a : ℕ) (g : Poly p) : raw p n (X^a*g) = map^[a] (raw p n g) := by
  rw [raw_apply, map_mul, map_pow, aeval_X]
  exact DucciAnnihilator.pow_eval (D p n) a (raw p n g)

theorem raw_surjective : Function.Surjective (raw p n) := by
  intro x
  refine ⟨∑ j : Fin n, x j • (X - 1 : Poly p) ^ (n-1-j.val), ?_⟩
  rw [_root_.map_sum]
  refine Eq.trans ?_ (eq_sum_smul_shiftZPow_basicTuple x).symm
  apply Finset.sum_congr rfl
  intro j _
  have hm : -((j.val+1 : ℕ) : ℤ) ≡ ((n-1-j.val : ℕ) : ℤ) [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1,by omega⟩
  rw [_root_.map_smul, raw_apply, map_pow, _root_.map_sub, aeval_X, map_one, D_sub_one,
    DucciAnnihilator.pow_eval, shiftZPow_eq_of_modEq hm, shiftZPow_ofNat]
  rfl

theorem raw_ambient (g : Poly p) : raw p n (ambient p n * g) = 0 := by
  have h : DucciAnnihilator.S p n ^ n = 1 := by
    apply LinearMap.ext
    intro x
    rw [DucciAnnihilator.pow_eval]
    exact shift_iterate_self x
  rw [raw_apply, map_mul, ambient, _root_.map_sub, map_pow, _root_.map_sub, aeval_X,
    map_one, D_sub_one, h, sub_self, zero_mul, LinearMap.zero_apply]

end

def full (p n : ℕ) [Fact p.Prime] [NeZero n] : AdjoinRoot (ambient p n) →ₗ[ZMod p] Tuple p n :=
  (raw p n).comp (AdjoinRoot.modByMonicHom ambient_monic)

theorem full_mk (g : Poly p) : full p n (AdjoinRoot.mk (ambient p n) g) = raw p n g := by
  rw [full, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_sub_mul_div,
    _root_.map_sub, raw_ambient, sub_zero]

theorem full_bijective : Function.Bijective (full p n) := by
  have : Module.Finite (ZMod p) (AdjoinRoot (ambient p n)) :=
    (AdjoinRoot.powerBasis ambient_ne).finite
  have := Module.finite_of_finite (ZMod p) (M := AdjoinRoot (ambient p n))
  apply Function.Surjective.bijective_of_nat_card_le
  · intro x
    obtain ⟨g,rfl⟩ := raw_surjective x
    exact ⟨_,full_mk g⟩
  · change Nat.card (AdjoinRoot (ambient p n)) ≤ Nat.card (Fin n → ZMod p)
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), (AdjoinRoot.powerBasis ambient_ne).finrank,
      AdjoinRoot.powerBasis_dim, ambient_degree, Nat.card_fun, Nat.card_fin]

theorem raw_eq (g h : Poly p) : raw p n g = raw p n h ↔ ambient p n ∣ g-h := by
  rw [← full_mk, ← full_mk, full_bijective.injective.eq_iff, AdjoinRoot.mk_eq_mk]

theorem feedback_coprime : IsCoprime (feedback p n) X := by
  apply IsCoprime.symm
  rw [prime_X.irreducible.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
  exact feedback_zero

theorem feedback_dvd : feedback p n ∣ X^(maxPer p n) - 1 := by
  have he : raw p n (X^(maxLen p n + maxPer p n) * 1) =
      raw p n (X^(maxLen p n) * 1) := by
    rw [raw_pow, raw_pow]
    exact map_iterate_maxLen_add_maxPer _
  rw [raw_eq, mul_one, mul_one, pow_add, ← mul_sub_one, ← factor] at he
  exact (feedback_coprime.pow_right).dvd_of_dvd_mul_left
    ((dvd_mul_left _ _).trans he)

/-- In the ambient cyclic module, the periodic part is exactly the ideal of T^k. -/
theorem cycle_iff (g : Poly p) :
    raw p n g ∈ cycleSubgroup p n ↔ X ^ k p n ∣ g := by
  rw [mem_cycleSubgroup_iff_iterate_maxPer_eq, ← raw_pow, raw_eq, ← sub_one_mul, ← factor]
  constructor
  · intro h
    have hc : IsCoprime X (X ^ maxPer p n - 1 : Poly p) := by
      rw [prime_X.irreducible.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero,
        eval_sub, eval_pow, eval_X, zero_pow (maxPer_pos p n).ne', eval_one]
      simp
    exact hc.pow_left.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans h)
  · intro h
    rw [mul_comm (X ^ k p n)]
    exact mul_dvd_mul feedback_dvd h

abbrev Register (p n : ℕ) := AdjoinRoot (feedback p n)

def step {p n : ℕ} (u : Register p n) := AdjoinRoot.root (feedback p n) * u

/-- Multiplication by T^k embeds the quotient by the feedback polynomial in the
ambient module. The coordinates here are tuples in the original Ducci convention. -/
def decode (p n : ℕ) [Fact p.Prime] [NeZero n] : Register p n →ₗ[ZMod p] Tuple p n :=
  (D p n ^ k p n).comp ((raw p n).comp (AdjoinRoot.modByMonicHom feedback_monic))

theorem decode_mk (g : Poly p) :
    decode p n (AdjoinRoot.mk (feedback p n) g) = raw p n (X ^ k p n * g) := by
  rw [decode, LinearMap.comp_apply, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    DucciAnnihilator.pow_eval]
  change map^[k p n] (raw p n (g %ₘ feedback p n)) = _
  rw [← raw_pow, raw_eq, ← mul_sub, ← factor, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),
    modByMonic_eq_sub_mul_div, sub_right_comm, sub_self, zero_sub, dvd_neg]
  exact dvd_mul_right _ _

theorem injective : Function.Injective (decode p n) := by
  intro u v
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨h,rfl⟩ := AdjoinRoot.mk_surjective v
  rw [decode_mk, decode_mk, raw_eq, ← mul_sub, ← factor, mul_dvd_mul_iff_left
    (pow_ne_zero _ X_ne_zero), AdjoinRoot.mk_eq_mk]
  exact id

theorem image (x : Tuple p n) : (∃ u, decode p n u = x) ↔ x ∈ cycleSubgroup p n := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective u
    rw [decode_mk, cycle_iff]
    exact dvd_mul_right _ _
  · obtain ⟨g,rfl⟩ := raw_surjective x
    rw [cycle_iff]
    rintro ⟨h,rfl⟩
    exact ⟨_,decode_mk h⟩

theorem transition (u : Register p n) : decode p n (step u) = map (decode p n u) := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective u
  rw [step, ← AdjoinRoot.mk_X, ← map_mul, decode_mk, decode_mk, mul_left_comm, raw_X]

/-- The linear map to tuples gives this equivalence onto the periodic subgroup. -/
def equiv (p n : ℕ) [Fact p.Prime] [NeZero n] : Register p n ≃ cycleSubgroup p n :=
  Equiv.ofBijective (fun u => ⟨decode p n u, (image _).mp ⟨u,rfl⟩⟩) (by
    constructor
    · exact fun _ _ h => injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨u,hu⟩ := (image _).mpr x.property
      exact ⟨u,Subtype.ext hu⟩)

theorem conjugacy (u : Register p n) :
    equiv p n (step u) = DucciFitting.p (equiv p n u) := Subtype.ext (transition u)

theorem iterate (u : Register p n) (d : ℕ) :
    decode p n (step^[d] u) = map^[d] (decode p n u) :=
  Function.Semiconj.iterate_right (show Function.Semiconj (decode p n) step map from transition) d u

theorem fixed_iff (u : Register p n) (d : ℕ) :
    step^[d] u = u ↔ map^[d] (decode p n u) = decode p n u := by
  rw [← iterate, injective.eq_iff]

theorem period (u : Register p n) :
    Function.minimalPeriod step u = per (decode p n u) := by
  apply eq_of_forall_dvd
  intro d
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  have hx := (mem_cycleSubgroup_iff_len_eq_zero _).mp ((image _).mp ⟨u,rfl⟩)
  have he := map_iterate_add_eq_iff_per_dvd (d := d) hx.le
  exact (fixed_iff u d).trans (by simpa only [zero_add, Function.iterate_zero_apply] using he)

theorem exact_count (d : ℕ) :
    Nat.card {u : Register p n // Function.minimalPeriod step u = d} =
      Nat.card {x : cycleSubgroup p n // per x.val = d} := by
  apply Nat.card_congr
  exact (equiv p n).subtypeEquiv (fun u => by rw [period]; rfl)

omit [Fact p.Prime] [NeZero n] in
theorem mul_powers (u : Register p n) (d : ℕ) :
    step^[d] u = AdjoinRoot.root (feedback p n)^d * u := by
  induction d with
  | zero => rw [pow_zero, one_mul, Function.iterate_zero_apply]
  | succ d ih =>
    rw [Function.iterate_succ_apply', step, ih, pow_succ', mul_assoc]

theorem rotate (u : Register p n) (b : ℕ) :
    decode p n ((AdjoinRoot.root (feedback p n)-1)^b * u) = shift^[b] (decode p n u) := by
  induction b with
  | zero => rw [pow_zero, one_mul, Function.iterate_zero_apply]
  | succ b ih =>
    rw [pow_succ', mul_assoc, sub_one_mul, _root_.map_sub]
    change decode p n (step _) - _ = _
    rw [transition, ih, Function.iterate_succ_apply']
    funext j
    rw [Pi.sub_apply, map_apply_eq_add_shift, add_sub_cancel_left]

theorem joint_iff (u : Register p n) (d b : ℕ) :
    step^[d] u = (AdjoinRoot.root (feedback p n)-1)^b * u ↔
      map^[d] (decode p n u) = shift^[b] (decode p n u) := by
  rw [← rotate, ← iterate, injective.eq_iff]

theorem joint_count {d : ℕ} (hd : 0 < d) (b : ℕ) :
    Nat.card {u : Register p n // step^[d] u = (AdjoinRoot.root (feedback p n)-1)^b * u} =
      Nat.card {x : Tuple p n // map^[d] x = shift^[b] x} := by
  let f : {u : Register p n // step^[d] u = (AdjoinRoot.root (feedback p n)-1)^b * u} →
      {x : Tuple p n // map^[d] x = shift^[b] x} :=
    fun u => ⟨decode p n u.val,(joint_iff u.val d b).mp u.property⟩
  apply Nat.card_congr
  apply Equiv.ofBijective f
  constructor
  · intro u v h
    exact Subtype.ext (injective (congrArg Subtype.val h))
  · intro x
    have hc : x.val ∈ cycleSubgroup p n := by
      rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
      refine ⟨d*n, Nat.mul_pos hd (NeZero.pos n), DucciTupleSmith.periodic_return (b := b) _ ?_⟩
      rw [shiftZPow_ofNat]
      exact x.property
    obtain ⟨u,hu⟩ := (image _).mpr hc
    exact ⟨⟨u,(joint_iff u d b).mpr (by rw [hu]; exact x.property)⟩,Subtype.ext hu⟩

theorem fixed_count {d : ℕ} (hd : 0 < d) :
    Nat.card {u : Register p n // step^[d] u = u} =
      Nat.card {x : Tuple p n // map^[d] x = x} := by
  simpa only [pow_zero, one_mul, Function.iterate_zero_apply] using
    joint_count (p := p) (n := n) hd 0

open DucciTupleSmith in
theorem smith {d : ℕ} (hd : 0 < d) (s : Fin n → ℤ) (U V : (Mat n)ˣ)
    (h : U.val * (DucciTupleSmith.D n ^ d - 1) * V.val = Matrix.diagonal s) :
    Nat.card {u : Register p n // step^[d] u = u} = ∏ i, Nat.gcd p (s i).natAbs := by
  rw [fixed_count hd]
  exact tuple_count (Fact.out : p.Prime).pos d 0 s U V (by rwa [pow_zero])

theorem nil_length : maxLen p n = k p n := by
  have h (a : ℕ) : map^[a] (basicTuple p n) ∈ cycleSubgroup p n ↔ k p n ≤ a := by
    have hr : raw p n (X^a) = map^[a] (basicTuple p n) := by
      rw [← mul_one (X^a : Poly p), raw_pow]
      have ho : raw p n 1 = basicTuple p n := by rw [raw_apply, map_one]; rfl
      rw [ho]
    rw [← hr, cycle_iff]
    exact pow_dvd_pow_iff (X_ne_zero (R := ZMod p)) (not_isUnit_X (R := ZMod p))
  apply le_antisymm
  · have hm := (mem_cycleSubgroup_iff_iterate_maxPer_eq _).mp ((h _).mpr (le_refl _))
    apply len_le_of_iterate_eq (maxPer_pos p n)
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hm
  · exact (h _).mp (map_iterate_maxLen_mem_cycleSubgroup _)

theorem register_card :
    Nat.card (Register p n) = p ^ (n - k p n) := by
  have : Module.Finite (ZMod p) (AdjoinRoot (feedback p n)) :=
    (AdjoinRoot.powerBasis feedback_monic.ne_zero).finite
  have hd := ambient_degree (p := p) (n := n)
  rw [← factor, natDegree_mul (pow_ne_zero _ X_ne_zero) feedback_monic.ne_zero, natDegree_X_pow] at hd
  rw [Register, Module.natCard_eq_pow_finrank (K := ZMod p),
    (AdjoinRoot.powerBasis feedback_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    Nat.card_eq_fintype_card, ZMod.card]
  congr 1
  omega

theorem feedback_unique {a : ℕ} {g : Poly p}
    (hf : ambient p n = X^a * g) (hg : g.eval 0 ≠ 0) :
    k p n = a ∧ feedback p n = g := by
  have eq := (factor (p := p) (n := n)).trans hf
  have ht (i : ℕ) (f : Poly p) (h : f.eval 0 ≠ 0) :
      (X^i * f).natTrailingDegree = i := by
    have h0 : f ≠ 0 := by intro hf; rw [hf, eval_zero] at h; exact h rfl
    have h1 : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr
      (Or.inr (by rw [coeff_zero_eq_eval_zero]; exact h))
    rw [natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) h0, natTrailingDegree_X_pow, h1, add_zero]
  have hk := congrArg natTrailingDegree eq
  rw [ht _ _ feedback_zero, ht _ _ hg] at hk
  rw [hk] at eq
  exact ⟨hk,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq⟩

/-- The nonzero primary factor is retained with multiplicity two. -/
theorem six_two :
    k 2 6 = 2 ∧ feedback 2 6 = X^4 + X^2 + 1 := by
  apply feedback_unique
  · have h2 : (2 : Poly 2) = 0 := by
      simpa only [map_ofNat, _root_.map_zero] using congrArg (C : ZMod 2 →+* Poly 2) (show (2 : ZMod 2) = 0 by decide)
    unfold ambient
    calc
      _ = X^2 * (X^4 + X^2 + 1) + 2 * (-3*X^5+7*X^4-10*X^3+7*X^2-3*X) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · simp

/-- The basis of the register consists of the increasing powers of T, including
the case of a zero-dimensional periodic part. -/
def basis (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Module.Basis (Fin (feedback p n).natDegree) (ZMod p) (Register p n) :=
  (AdjoinRoot.powerBasis feedback_monic.ne_zero).basis

theorem basis_apply (i : Fin (feedback p n).natDegree) :
    basis p n i = AdjoinRoot.root (feedback p n) ^ i.val :=
  (AdjoinRoot.powerBasis feedback_monic.ne_zero).basis_eq_pow i

theorem step_next (i j : Fin (feedback p n).natDegree) (hj : j.val = i.val + 1) :
    step (basis p n i) = basis p n j := by
  rw [step, basis_apply, basis_apply, hj, pow_succ']

theorem step_last (i : Fin (feedback p n).natDegree) (hi : i.val + 1 = (feedback p n).natDegree) :
    step (basis p n i) =
      - ∑ j ∈ Finset.range (feedback p n).natDegree,
        (feedback p n).coeff j • (AdjoinRoot.root (feedback p n))^j := by
  have he : AdjoinRoot.mk (feedback p n) (feedback p n) = 0 := AdjoinRoot.mk_self
  have hh := congrArg (AdjoinRoot.mk (feedback p n))
    (as_sum_range_C_mul_X_pow (feedback p n))
  rw [he, Finset.sum_range_succ, _root_.map_add, _root_.map_sum,
    coeff_natDegree, feedback_monic.leadingCoeff, map_one, one_mul, map_pow, AdjoinRoot.mk_X] at hh
  rw [step, basis_apply, ← pow_succ', hi]
  apply eq_neg_of_add_eq_zero_right
  convert hh.symm using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq]

theorem root_period :
    AdjoinRoot.root (feedback p n) ^ maxPer p n = 1 := by
  have he := AdjoinRoot.mk_eq_zero.mpr (feedback_dvd (p := p) (n := n))
  rwa [_root_.map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero] at he

theorem root_unit : IsUnit (AdjoinRoot.root (feedback p n)) := by
  let t := AdjoinRoot.root (feedback p n)
  have he : t^(maxPer p n - 1) * t = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (maxPer_pos p n)]
    exact root_period
  exact ⟨⟨t,t^(maxPer p n - 1),(mul_comm _ _).trans he,he⟩,rfl⟩

theorem step_bijective : Function.Bijective (step (p := p) (n := n)) :=
  IsUnit.isUnit_iff_mulLeft_bijective.mp (root_unit (p := p) (n := n))

section
omit [NeZero n]

def toRegister (p n : ℕ) [Fact p.Prime] :
    AdjoinRoot (Q p n) →ₐ[ZMod p] Register p n :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (AdjoinRoot.root (feedback p n) - 1) (by
    change aeval (AdjoinRoot.root (feedback p n) - 1) (Q p n) = 0
    have hh := (AdjoinRoot.aeval_eq (f := feedback p n) (feedback p n)).trans AdjoinRoot.mk_self
    rw [show feedback p n = (Q p n).comp (X-1) from rfl, aeval_comp, _root_.map_sub,
      aeval_X, map_one] at hh
    exact hh)

def ofRegister (p n : ℕ) [Fact p.Prime] :
    Register p n →ₐ[ZMod p] AdjoinRoot (Q p n) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (AdjoinRoot.root (Q p n) + 1) (by
    change aeval (AdjoinRoot.root (Q p n) + 1) (feedback p n) = 0
    rw [feedback, aeval_comp, _root_.map_sub, aeval_X, map_one, add_sub_cancel_right,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

def changeVariable (p n : ℕ) [Fact p.Prime] :
    AdjoinRoot (Q p n) ≃ₐ[ZMod p] Register p n :=
  AlgEquiv.ofAlgHom (toRegister p n) (ofRegister p n)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, ofRegister, AdjoinRoot.liftAlgHom_root, _root_.map_add,
        map_one, toRegister, AdjoinRoot.liftAlgHom_root, sub_add_cancel]
      rfl))
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, toRegister, AdjoinRoot.liftAlgHom_root, _root_.map_sub,
        map_one, ofRegister, AdjoinRoot.liftAlgHom_root, add_sub_cancel_right]
      rfl))

theorem variable_identity :
    changeVariable p n (1 + AdjoinRoot.root (Q p n)) =
      AdjoinRoot.root (feedback p n) := by
  change toRegister p n (1 + AdjoinRoot.root (Q p n)) = _
  rw [_root_.map_add, map_one, toRegister, AdjoinRoot.liftAlgHom_root, add_comm, sub_add_cancel]

end

open DucciCycleCount
open scoped ArithmeticFunction.Moebius

theorem cycles (p n d : ℕ) [Fact p.Prime] [NeZero n] (hd : 0 < d) :
    number (step (p := p) (n := n)) d =
      number (DucciFitting.p (m := p) (n := n)) d := by
  have : Finite (Register p n) := Finite.of_injective _ (injective (p := p) (n := n))
  exact invariant _ d hd (equiv p n) conjugacy

theorem smith_moebius (p n d : ℕ) [Fact p.Prime] [NeZero n] (hd : 0 < d) :
    (d : ℤ) * number (step (p := p) (n := n)) d =
      ∑ z ∈ d.divisorsAntidiagonal, μ z.1 *
        (DucciIntegralDiagonal.count p (DucciTupleSmith.D n ^ z.2 - 1) : ℤ) := by
  rw [cycles p n d hd]
  exact smith_cycles p n d hd

end DucciLFSR
