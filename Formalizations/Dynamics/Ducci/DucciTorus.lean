module

public import Formalizations.Dynamics.Ducci.DucciIntegralDiagonal
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Real torus torsion, Smith factors of fixed groups and exact-period counts


## Results and constructions

* `DucciTorus.toAddCircle_iff`
* `DucciTorus.embed_injective`
* `DucciTorus.embed_iff`
* `DucciTorus.embed_map`
* `DucciTorus.embed_shift`
* `DucciTorus.embed_iterate_map`
* `DucciTorus.embed_iterate_shift`
* `DucciTorus.embed_shiftZPow`
* `DucciTorus.torsionEquiv_apply`
* `DucciTorus.embed_period`
* `DucciTorus.joint_count`
* `DucciTorus.integer_shift_count`
* `DucciTorus.fixed_count`
* `DucciTorus.smith_moebius`
* `DucciTorus.exact_period`
* `DucciTorus.action_apply`
* `DucciTorus.action_mul`
* `DucciTorus.action_sub`
* `DucciTorus.action_one`
* `DucciTorus.action_diagonal`
* `DucciTorus.action_H`
* `DucciTorus.action_D`
* `DucciTorus.action_pow`
* `DucciTorus.mem_fixedGroup`
* `DucciTorus.circle_infinite`
* `DucciTorus.kernel_card`
* `DucciTorus.finite_kernel_iff`
* `DucciTorus.fixed_finite_iff`
* `DucciTorus.fixed_infinite_iff`
* `DucciTorus.fixed_card`
* `DucciTorus.embed_action`
* `DucciTorus.kernel_torsion_card`
* `DucciTorus.fixed_torsion_card`
* `DucciTorus.project_surjective`
* `DucciTorus.project_kernel`
* `DucciTorus.realQuotientEquiv_mk`
* `DucciTorus.project_action`
* `DucciTorus.continuous_action`
* `DucciTorus.project_embed`
* `DucciTorus.circleEquiv`
* `DucciTorus.torsionEquiv`
* `DucciTorus.kernelFactors`
* `DucciTorus.fixedFactors`
* `DucciTorus.kernelTorsionEquiv`
* `DucciTorus.realQuotientEquiv`
-/

@[expose] public section
noncomputable section

namespace DucciTorus

open Papers.arxiv_2502_03345 DucciTupleSmith DucciFitting DucciTransientComplete
open scoped Classical ArithmeticFunction.Moebius

abbrev Torus (n : ℕ) := UnitAddTorus (Fin n)

variable {m n : ℕ}

section Torsion

variable [NeZero m]

theorem toAddCircle_iff (z : UnitAddCircle) :
    (∃ x : ZMod m, ZMod.toAddCircle x = z) ↔ m • z = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← map_nsmul]
    simp [nsmul_eq_mul]
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    intro hz
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨j, hj⟩ := hz
    refine ⟨(j : ZMod m), ?_⟩
    rw [ZMod.toAddCircle_intCast]
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm] at hj
    rw [(div_eq_iff (by exact_mod_cast NeZero.ne m : (m : ℝ) ≠ 0)).mpr hj]

/-- Division by the modulus in each circle coordinate. -/
def embed (m n : ℕ) [NeZero m] : X m n →+ Torus n where
  toFun x i := ZMod.toAddCircle (x i)
  map_zero' := by funext i; exact _root_.map_zero ZMod.toAddCircle
  map_add' x y := by funext i; exact _root_.map_add ZMod.toAddCircle (x i) (y i)

theorem embed_injective (m n : ℕ) [NeZero m] : Function.Injective (embed m n) := by
  intro x y h
  exact funext fun i => ZMod.toAddCircle_injective m (congrFun h i)

theorem embed_iff (z : Torus n) :
    (∃ x : X m n, embed m n x = z) ↔ m • z = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact funext fun i => (toAddCircle_iff (m := m) _).mp ⟨x i, rfl⟩
  · intro h
    choose x hx using fun i => (toAddCircle_iff (m := m) (z i)).mpr (congrFun h i)
    exact ⟨x, funext hx⟩

theorem embed_map (x : X m n) :
    embed m n (map x) = map (embed m n x) := by
  funext i
  exact _root_.map_add ZMod.toAddCircle _ _

theorem embed_shift (x : X m n) :
    embed m n (shift x) = shift (embed m n x) := rfl

theorem embed_iterate_map (e : ℕ) (x : X m n) :
    embed m n (map^[e] x) = map^[e] (embed m n x) :=
  (show Function.Semiconj (embed m n) map map from embed_map).iterate_right e x

theorem embed_iterate_shift (b : ℕ) (x : X m n) :
    embed m n (shift^[b] x) = shift^[b] (embed m n x) :=
  (show Function.Semiconj (embed m n) shift shift from embed_shift).iterate_right b x

theorem embed_shiftZPow (hn : 0 < n) (b : ℤ) (x : X m n) :
    embed m n (shiftZPow b x) = shiftZPow b (embed m n x) := by
  rw [shiftZPow_eq_iterate_mod hn, shiftZPow_eq_iterate_mod hn, embed_iterate_shift]

/-- An injective parametrisation of precisely the points killed by `m`. -/
def ontoTorsion {G H : Type*} [AddCommGroup G] [AddCommGroup H] (m : ℕ)
    (f : G →+ H) (hi : Function.Injective f)
    (hr : ∀ z, (∃ x, f x = z) ↔ m • z = 0) :
    G ≃+ AddSubgroup.torsionBy H m :=
  AddEquiv.ofBijective
    (f.codRestrict (AddSubgroup.torsionBy H m)
      (fun x => AddSubgroup.torsionBy.nsmul_iff.mpr ((hr _).mp ⟨x, rfl⟩)))
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun z => by
      obtain ⟨x, hx⟩ := (hr z.val).mpr (AddSubgroup.torsionBy.nsmul_iff.mp z.property)
      exact ⟨x, Subtype.ext hx⟩⟩

/-- The real circle points killed by `m` are exactly the fractions with denominator `m`. -/
def circleEquiv (m : ℕ) [NeZero m] :
    ZMod m ≃+ AddSubgroup.torsionBy UnitAddCircle m :=
  ontoTorsion m ZMod.toAddCircle (ZMod.toAddCircle_injective m) toAddCircle_iff

/-- Pointwise division by `m` identifies finite tuples with the actual toral torsion. -/
def torsionEquiv (m n : ℕ) [NeZero m] :
    X m n ≃+ AddSubgroup.torsionBy (Torus n) m :=
  ontoTorsion m (embed m n) (embed_injective m n) embed_iff

theorem torsionEquiv_apply (x : X m n) (i : Fin n) :
    (torsionEquiv m n x).val i = ↑((x i).val / m : ℝ) :=
  ZMod.toAddCircle_apply (x i)

theorem embed_period (x : X m n) :
    Function.minimalPeriod map (embed m n x) = Function.minimalPeriod map x := by
  apply eq_of_forall_dvd
  intro d
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd,
    ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change map^[d] (embed m n x) = embed m n x ↔ map^[d] x = x
  rw [← embed_iterate_map, (embed_injective m n).eq_iff]

private theorem transfer (m n : ℕ) [NeZero m] (P : Torus n → Prop) :
    Nat.card {z : Torus n // m • z = 0 ∧ P z} =
      Nat.card {x : X m n // P (embed m n x)} := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun x => ⟨embed m n x.val, (embed_iff _).mp ⟨x.val, rfl⟩, x.property⟩) ?_
  constructor
  · intro x y h
    exact Subtype.ext (embed_injective m n (congrArg Subtype.val h))
  · rintro ⟨z, hz, hp⟩
    obtain ⟨x, rfl⟩ := (embed_iff _).mpr hz
    exact ⟨⟨x, hp⟩, rfl⟩

variable (m n) in
theorem joint_count (e b : ℕ) :
    Nat.card {z : Torus n // m • z = 0 ∧ map^[e] z = shift^[b] z} =
      DucciIntegralDiagonal.count m (D n ^ e - H n ^ b) := by
  rw [transfer]
  simp_rw [← embed_iterate_map, ← embed_iterate_shift, (embed_injective m n).eq_iff]
  obtain ⟨U, V, h⟩ :=
    (DucciIntegralDiagonal.exists_diagonal (D n ^ e - H n ^ b)).choose_spec
  exact tuple_count (NeZero.pos m) e b _ U V h

variable (m n) in
theorem integer_shift_count (hn : 0 < n) (e : ℕ) (b : ℤ) :
    Nat.card {z : Torus n // m • z = 0 ∧ map^[e] z = shiftZPow b z} =
      DucciIntegralDiagonal.count m (D n ^ e - H n ^ (b % (n : ℤ)).toNat) := by
  simp_rw [shiftZPow_eq_iterate_mod hn]
  exact joint_count m n e _

variable (m n) in
theorem fixed_count (e : ℕ) :
    Nat.card {z : Torus n // m • z = 0 ∧ map^[e] z = z} =
      DucciIntegralDiagonal.count m (D n ^ e - 1) := by
  simpa only [Function.iterate_zero_apply, pow_zero] using joint_count m n e 0

private theorem minimal_period_cycle (x : cycleSubgroup m n) :
    Function.minimalPeriod p x = Function.minimalPeriod map x.val := by
  apply eq_of_forall_dvd
  intro d
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd,
    ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change p^[d] x = x ↔ map^[d] x.val = x.val
  rw [Subtype.ext_iff, DucciIntrinsic.p_iterate_val]

private def periodicPoints (m n d : ℕ) [NeZero m] (hd : 0 < d) :
    {x : X m n // Function.minimalPeriod map x = d} ≃
      {k : cycleSubgroup m n // ExactPeriod p d k} where
  toFun x := by
    have hx : map^[d] x.val = x.val :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq x.property)
    let k : cycleSubgroup m n := ⟨x.val, (mem_cycleSubgroup_iff_mem_cycle_self _).mpr
      ((mem_cycle_self_iff_exists_pos_iterate_eq _).mpr ⟨d, hd, hx⟩)⟩
    exact ⟨k, (minimal_period_cycle k).trans x.property⟩
  invFun k := ⟨k.val.val, (minimal_period_cycle k.val).symm.trans k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (m n) in
/-- The Smith–Möbius formula accepts any valid family of integer diagonalizations. -/
theorem smith_moebius (d : ℕ) (hd : 0 < d) (s : ℕ → Fin n → ℤ)
    (diag : ∀ e ∈ d.divisors, ∃ U V : (Mat n)ˣ,
      U.val * (D n ^ e - 1) * V.val = Matrix.diagonal (s e)) :
    (Nat.card {z : Torus n // m • z = 0 ∧ Function.minimalPeriod map z = d} : ℤ) =
      ∑ z ∈ d.divisorsAntidiagonal,
        μ z.1 * (DucciJointTheorem.smithProduct m (s z.2) : ℤ) := by
  rw [transfer]
  simp_rw [embed_period]
  rw [Nat.card_congr (periodicPoints m n d hd)]
  exact DucciMoebius.smith_moebius m n d hd s diag

variable (m n) in
/-- The exact-period count uses the ambient dynamical period, with no supplied witnesses. -/
theorem exact_period (d : ℕ) (hd : 0 < d) :
    (Nat.card {z : Torus n // m • z = 0 ∧ Function.minimalPeriod map z = d} : ℤ) =
      ∑ z ∈ d.divisorsAntidiagonal,
        μ z.1 * (DucciIntegralDiagonal.count m (D n ^ z.2 - 1) : ℤ) :=
  smith_moebius m n d hd
    (fun e => DucciIntegralDiagonal.entries (D n ^ e - 1))
    (fun e _ => (DucciIntegralDiagonal.exists_diagonal (D n ^ e - 1)).choose_spec)

end Torsion

/-- The integer matrix action on the product of real circles. -/
def action (A : Mat n) : Torus n →+ Torus n where
  toFun z i := ∑ j, A i j • z j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [smul_add, Finset.sum_add_distrib]

theorem action_apply (A : Mat n) (z : Torus n) (i : Fin n) :
    action A z i = ∑ j, A i j • z j := rfl

theorem action_mul (A B : Mat n) (z : Torus n) :
    action (A * B) z = action A (action B z) := by
  funext i
  simp only [action_apply, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

theorem action_sub (A B : Mat n) (z : Torus n) :
    action (A - B) z = action A z - action B z := by
  funext i
  simp only [action_apply, Matrix.sub_apply, sub_smul, Pi.sub_apply, Finset.sum_sub_distrib]

theorem action_one (z : Torus n) : action 1 z = z := by
  funext i
  simp [action_apply, Matrix.one_apply, ite_smul]

theorem action_diagonal (s : Fin n → ℤ) (z : Torus n) (i : Fin n) :
    action (Matrix.diagonal s) z i = s i • z i := by
  simp [action_apply, Matrix.diagonal_apply, ite_smul]

theorem action_H (z : Torus n) : action (H n) z = shift z := by
  funext i
  simp [action_apply, H, shift_apply_mk, ite_smul]

theorem action_D (z : Torus n) : action (D n) z = map z := by
  rw [map_eq_add_shift, ← action_H]
  funext i
  simp [D, action_apply, Matrix.one_apply, add_smul, Finset.sum_add_distrib, ite_smul]

theorem action_pow (A : Mat n) (f : Torus n → Torus n)
    (hf : ∀ z, action A z = f z) (e : ℕ) (z : Torus n) :
    action (A ^ e) z = f^[e] z := by
  induction e with
  | zero => rw [pow_zero, action_one]; rfl
  | succ e ih =>
    rw [pow_succ', action_mul, ih, hf, Function.iterate_succ_apply']

/-- The kernel of the integer return matrix on the full real torus. -/
abbrev fixedGroup (n e : ℕ) := (action (D n ^ e - 1)).ker

theorem mem_fixedGroup (e : ℕ) (z : Torus n) :
    z ∈ fixedGroup n e ↔ map^[e] z = z := by
  change action (D n ^ e - 1) z = 0 ↔ _
  rw [action_sub, action_pow _ map action_D, action_one, sub_eq_zero]

/-- Every unimodular integer matrix acts as an additive automorphism of the torus. -/
def actionUnit (U : (Mat n)ˣ) : Torus n ≃+ Torus n where
  toFun := action U.val
  invFun := action U.inv
  left_inv z := by rw [← action_mul, U.inv_val, action_one]
  right_inv z := by rw [← action_mul, U.val_inv, action_one]
  map_add' := _root_.map_add _

def kernelTransport (A : Mat n) (U V : (Mat n)ˣ) :
    (action (U.val * A * V.val)).ker ≃+ (action A).ker where
  toEquiv := (actionUnit V).toEquiv.subtypeEquiv fun z => by
    change action (U.val * A * V.val) z = 0 ↔ action A (action V.val z) = 0
    rw [action_mul, action_mul]
    exact map_eq_zero_iff (actionUnit U) (actionUnit U).injective
  map_add' x y := Subtype.ext (_root_.map_add (action V.val) x.val y.val)

/-- On a diagonal matrix the coordinates separate into honest torsion subgroups. -/
def diagonalEquiv (s : Fin n → ℤ) :
    (action (Matrix.diagonal s)).ker ≃+
      ((i : Fin n) → AddSubgroup.torsionBy UnitAddCircle (s i)) where
  toFun z i := ⟨z.val i, by
    change s i • z.val i = 0
    rw [← action_diagonal s]
    exact congrFun (AddMonoidHom.mem_ker.mp z.property) i⟩
  invFun x := ⟨fun i => (x i).val, by
    apply AddMonoidHom.mem_ker.mpr
    funext i
    rw [action_diagonal]
    exact (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A zero Smith entry leaves the whole circle. -/
def zeroFactor (s : ℤ) (hs : s = 0) :
    AddSubgroup.torsionBy UnitAddCircle s ≃+ UnitAddCircle where
  toFun z := z.val
  invFun z := ⟨z, by change s • z = 0; rw [hs, zero_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A nonzero entry contributes a finite cyclic group of its absolute order. -/
def cyclicFactor (s : ℤ) (hs : s ≠ 0) :
    AddSubgroup.torsionBy UnitAddCircle s ≃+ ZMod s.natAbs := by
  letI : NeZero s.natAbs := ⟨Int.natAbs_ne_zero.mpr hs⟩
  have he : AddSubgroup.torsionBy UnitAddCircle s =
      AddSubgroup.torsionBy UnitAddCircle (s.natAbs : ℤ) := by
    ext x
    rw [AddSubgroup.torsionBy.nsmul_iff, natAbs_nsmul_eq_zero]
    rfl
  rw [he]
  exact (circleEquiv s.natAbs).symm

/-- Split zero and nonzero diagonal entries, retaining the group law. -/
def splitFactors (s : Fin n → ℤ) :
    ((i : Fin n) → AddSubgroup.torsionBy UnitAddCircle (s i)) ≃+
      (({i : Fin n // s i = 0} → UnitAddCircle) ×
       ((i : {i : Fin n // s i ≠ 0}) → ZMod (s i.val).natAbs)) := by
  let G := fun i : Fin n => AddSubgroup.torsionBy UnitAddCircle (s i)
  let e : ((i : Fin n) → G i) ≃+
      (((i : {i : Fin n // s i = 0}) → G i.val) ×
       ((i : {i : Fin n // s i ≠ 0}) → G i.val)) :=
    { toEquiv := Equiv.piEquivPiSubtypeProd (fun i => s i = 0) (fun i => ↥(G i))
      map_add' := fun _ _ => rfl }
  exact e.trans (AddEquiv.prodCongr
    (AddEquiv.piCongrRight fun i => zeroFactor _ i.property)
    (AddEquiv.piCongrRight fun i => cyclicFactor _ i.property))

/-- Transport along any given unimodular diagonalization, without invariant-factor ordering. -/
def kernelEquiv (A : Mat n) (s : Fin n → ℤ) (U V : (Mat n)ˣ)
    (h : U.val * A * V.val = Matrix.diagonal s) :
    (action A).ker ≃+ ((i : Fin n) → AddSubgroup.torsionBy UnitAddCircle (s i)) := by
  have e := (kernelTransport A U V).symm
  rw [h] at e
  exact e.trans (diagonalEquiv s)

/-- The product indexed by Smith entries, including the circle for every zero. -/
abbrev Factors (s : Fin n → ℤ) :=
  (({i : Fin n // s i = 0} → UnitAddCircle) ×
   ((i : {i : Fin n // s i ≠ 0}) → ZMod (s i.val).natAbs))

def kernelFactors (A : Mat n) (s : Fin n → ℤ) (U V : (Mat n)ˣ)
    (h : U.val * A * V.val = Matrix.diagonal s) :
    (action A).ker ≃+ Factors s :=
  (kernelEquiv A s U V h).trans (splitFactors s)

/-- The entire fixed group, with no external choice of unimodular matrices. -/
def fixedFactors (n e : ℕ) :
    fixedGroup n e ≃+ Factors (DucciIntegralDiagonal.entries (D n ^ e - 1)) := by
  let A := D n ^ e - 1
  let h := (DucciIntegralDiagonal.exists_diagonal A).choose_spec
  exact kernelFactors A _ h.choose h.choose_spec.choose h.choose_spec.choose_spec

theorem circle_infinite : Infinite UnitAddCircle := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact (AddCircle.equivIco (1 : ℝ) 0).infinite_iff.mpr
    (Set.infinite_coe_iff.mpr (Set.Ico_infinite (by simp)))

private theorem factor_card (s : ℤ) :
    Nat.card (AddSubgroup.torsionBy UnitAddCircle s) = s.natAbs := by
  by_cases hs : s = 0
  · have := circle_infinite
    rw [Nat.card_congr (zeroFactor s hs).toEquiv, Nat.card_eq_zero_of_infinite, hs]
    rfl
  · rw [Nat.card_congr (cyclicFactor s hs).toEquiv, Nat.card_zmod]

private theorem unit_det (U : (Mat n)ˣ) : U.val.det.natAbs = 1 :=
  Int.isUnit_iff_natAbs_eq.mp (U.isUnit.map Matrix.detMonoidHom)

/-- For a singular matrix `Nat.card` is zero here because its kernel is infinite. -/
theorem kernel_card (A : Mat n) :
    Nat.card (action A).ker = A.det.natAbs := by
  obtain ⟨s, U, V, h⟩ := DucciIntegralDiagonal.exists_diagonal A
  rw [Nat.card_congr (kernelEquiv A s U V h).toEquiv, Nat.card_pi]
  simp_rw [factor_card]
  calc
    _ = (∏ i, s i).natAbs := (map_prod Int.natAbsHom s Finset.univ).symm
    _ = A.det.natAbs := by
      rw [← Matrix.det_diagonal, ← h, Matrix.det_mul, Matrix.det_mul,
        Int.natAbs_mul, Int.natAbs_mul, unit_det, unit_det, one_mul, mul_one]

theorem finite_kernel_iff (A : Mat n) :
    Finite (action A).ker ↔ A.det ≠ 0 := by
  rw [← Int.natAbs_ne_zero, ← kernel_card, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
  exact ⟨fun h => ⟨⟨0⟩, h⟩, And.right⟩

theorem fixed_finite_iff (n e : ℕ) :
    Finite (fixedGroup n e) ↔ (D n ^ e - 1).det ≠ 0 :=
  finite_kernel_iff _

theorem fixed_infinite_iff (n e : ℕ) :
    Infinite (fixedGroup n e) ↔ (D n ^ e - 1).det = 0 := by
  rw [← not_finite_iff_infinite, fixed_finite_iff, not_ne_iff]

theorem fixed_card (n e : ℕ) :
    Nat.card (fixedGroup n e) = (D n ^ e - 1).det.natAbs :=
  kernel_card _

section KernelTorsion

open DucciJointTheorem

/-- The toral parametrisation respects the action of every integer matrix. -/
theorem embed_action [NeZero m] (A : Mat n) (x : X m n) :
    embed m n (matrixHom m (red m A) x) = action A (embed m n x) := by
  funext i
  change ZMod.toAddCircle (∑ j, ((A i j : ℤ) : ZMod m) * x j) =
    ∑ j, A i j • ZMod.toAddCircle (x j)
  simp_rw [← zsmul_eq_mul, _root_.map_sum, _root_.map_zsmul]

def kernelEmbedding (m : ℕ) [NeZero m] (A : Mat n) :
    (matrixHom m (red m A)).ker →+ (action A).ker :=
  ((embed m n).comp (matrixHom m (red m A)).ker.subtype).codRestrict (action A).ker
    (fun x => by
      change action A (embed m n x.val) = 0
      rw [← embed_action, AddMonoidHom.mem_ker.mp x.property, _root_.map_zero])

/-- Actual `m`-torsion of the full toral kernel, as a group. -/
def kernelTorsionEquiv (m : ℕ) [NeZero m] (A : Mat n) :
    (matrixHom m (red m A)).ker ≃+ AddSubgroup.torsionBy (action A).ker m := by
  apply ontoTorsion m (kernelEmbedding m A)
  · intro x y heq
    exact Subtype.ext (embed_injective m n (congrArg Subtype.val heq))
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact Subtype.ext ((embed_iff (m := m) _).mp ⟨x.val, rfl⟩)
    · intro hz
      obtain ⟨x, hx⟩ := (embed_iff (m := m) z.val).mpr (congrArg Subtype.val hz)
      have hk : matrixHom m (red m A) x = 0 := by
        apply embed_injective m n
        rw [embed_action, hx, _root_.map_zero]
        exact z.property
      exact ⟨⟨x, hk⟩, Subtype.ext hx⟩

theorem kernel_torsion_card (m : ℕ) [NeZero m] (A : Mat n) (s : Fin n → ℤ)
    (U V : (Mat n)ˣ) (h : U.val * A * V.val = Matrix.diagonal s) :
    Nat.card (AddSubgroup.torsionBy (action A).ker m) =
      ∏ i, Nat.gcd m (s i).natAbs := by
  rw [← Nat.card_congr (kernelTorsionEquiv m A).toEquiv]
  have h' : U.val * (A ^ 1 - (0 : Mat n) ^ 1) * V.val = Matrix.diagonal s := by
    simpa using h
  have hc := joint (NeZero.pos m) A 0 1 1 s U V h'
  unfold jointCount relationHom relationMatrix at hc
  rw [pow_one, pow_one, sub_zero] at hc
  exact hc

theorem fixed_torsion_card (m n e : ℕ) [NeZero m] :
    Nat.card (AddSubgroup.torsionBy (fixedGroup n e) m) =
      DucciIntegralDiagonal.count m (D n ^ e - 1) := by
  obtain ⟨U, V, h⟩ := (DucciIntegralDiagonal.exists_diagonal (D n ^ e - 1)).choose_spec
  exact kernel_torsion_card m _ _ U V h

end KernelTorsion

section RealCoordinates

/-- Coordinatewise reduction modulo the integer lattice. -/
def project (n : ℕ) : (Fin n → ℝ) →+ Torus n where
  toFun x i := (x i : UnitAddCircle)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The copy of the integer lattice inside the real vector space. -/
def lattice (n : ℕ) : AddSubgroup (Fin n → ℝ) :=
  AddMonoidHom.range
    (AddMonoidHom.mk' (fun k : Fin n → ℤ => fun i => (k i : ℝ))
      (by intro x y; funext i; simp))

theorem project_surjective (n : ℕ) : Function.Surjective (project n) := by
  intro z
  choose x hx using fun i => QuotientAddGroup.mk_surjective (z i)
  exact ⟨x, funext hx⟩

theorem project_kernel (n : ℕ) : (project n).ker = lattice n := by
  ext x
  change project n x = 0 ↔ ∃ k : Fin n → ℤ, (fun i => (k i : ℝ)) = x
  have he (i : Fin n) : project n x i = 0 ↔ ∃ k : ℤ, (k : ℝ) = x i := by
    change (↑(x i) : UnitAddCircle) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
  constructor
  · intro hx
    choose k hk using fun i => (he i).mp (congrFun hx i)
    exact ⟨k, funext hk⟩
  · rintro ⟨k, hk⟩
    exact funext fun i => (he i).mpr ⟨k i, congrFun hk i⟩

/-- The product model agrees with the literal quotient of real vectors by integer vectors. -/
def realQuotientEquiv (n : ℕ) : ((Fin n → ℝ) ⧸ lattice n) ≃+ Torus n :=
  (QuotientAddGroup.quotientAddEquivOfEq (project_kernel n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (project n) (project_surjective n))

theorem realQuotientEquiv_mk (x : Fin n → ℝ) :
    realQuotientEquiv n (QuotientAddGroup.mk x) = project n x := by
  simp only [realQuotientEquiv, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

theorem project_action (A : Mat n) (x : Fin n → ℝ) :
    project n ((A.map (Int.castRingHom ℝ)).mulVec x) = action A (project n x) := by
  funext i
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change f (∑ j, ((A i j : ℤ) : ℝ) * x j) = ∑ j, A i j • f (x j)
  simp_rw [← zsmul_eq_mul, _root_.map_sum, _root_.map_zsmul]

theorem continuous_action (A : Mat n) : Continuous (action A) := by
  apply continuous_pi
  intro i
  simp only [action_apply]
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).zsmul (A i j)

theorem project_embed [NeZero m] (x : X m n) :
    project n (fun i => ((x i).val / m : ℝ)) = embed m n x :=
  funext fun i => (ZMod.toAddCircle_apply (x i)).symm

end RealCoordinates

end DucciTorus
