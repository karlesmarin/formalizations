module
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Prod

/-!
# Powers of triangular actions and the projector identity for a Frobenius sum


## Results and constructions

* `DucciIIICocycle.M_succ`
* `DucciIIICocycle.M_succ'`
* `DucciIIICocycle.factor`
* `DucciIIICocycle.eigen`
* `DucciIIICocycle.projector`
* `DucciIIICocycle.block_apply`
* `DucciIIICocycle.block_pow`
* `DucciIIICocycle.cocycle`
-/

@[expose] public section
namespace DucciIIICocycle

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- Suma de Frobenius en un álgebra asociativa, también para matrices y endomorfismos. -/
def M (A : S) (u : R) (f : ℕ) : S :=
  ∑ i ∈ Finset.range f, u ^ (f-1-i) • A ^ i

theorem M_succ (A : S) (u : R) (f : ℕ) :
    M A u (f+1) = u • M A u f + A ^ f := by
  unfold M
  rw [Finset.sum_range_succ, Finset.smul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
  refine congrArg (· + A ^ f) (Finset.sum_congr rfl fun i hi => ?_)
  have := Finset.mem_range.mp hi
  rw [smul_smul, ← pow_succ', show f-1-i+1 = f-i by omega]

theorem M_succ' (A : S) (u : R) (f : ℕ) :
    M A u (f+1) = A * M A u f + u ^ f • (1 : S) := by
  unfold M
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero]
  refine congrArg (· + u ^ f • (1 : S)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_smul_comm, ← pow_succ', show f-1-i = f-(i+1) by omega]

theorem factor (A : S) (u : R) (f : ℕ) :
    (algebraMap R S u - A) * M A u f = algebraMap R S (u ^ f) - A ^ f := by
  rw [sub_mul, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
    sub_eq_sub_iff_add_eq_add, ← M_succ, M_succ', add_comm]

theorem eigen {A : S} {ω : R} {f : ℕ} (hA : A ^ f = 1) (hω : ω ^ f = 1) :
    A * M A ω f = ω • M A ω f := by
  have h := factor A ω f
  rw [hA, hω, map_one, sub_self, sub_mul, sub_eq_zero, ← Algebra.smul_def] at h
  exact h.symm

theorem projector {A : S} {ω : R} {f : ℕ} (hA : A ^ f = 1) (hω : ω ^ f = 1) :
    (M A ω f)^2 = ((f : R) * ω ^ (f-1)) • M A ω f := by
  have hp (i : ℕ) : A ^ i * M A ω f = ω ^ i • M A ω f := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' A, mul_assoc, ih, mul_smul_comm, eigen hA hω, smul_smul, pow_succ]
  rw [pow_two]
  conv_lhs => lhs; unfold M
  rw [Finset.sum_mul]
  calc
    _ = ∑ _i ∈ Finset.range f, ω ^ (f-1) • M A ω f := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [smul_mul_assoc, hp, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ f-1)]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R, smul_smul]

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]

/-- Acción triangular con término de traslación lineal. -/
def block (u : R) (b : V →ₗ[R] W) (A : Module.End R V) : Module.End R (W × V) :=
  ((u • LinearMap.fst R W V) + b.comp (LinearMap.snd R W V)).prod
    (A.comp (LinearMap.snd R W V))

theorem block_apply (u : R) (b : V →ₗ[R] W) (A : Module.End R V) (x : W) (v : V) :
    block u b A (x,v) = (u • x + b v, A v) := rfl

/-- El término superior derecho de la potencia es la composición de b con M. -/
theorem block_pow (u : R) (b : V →ₗ[R] W) (A : Module.End R V) (f : ℕ) :
    (block u b A)^f = block (u^f) (b.comp (M A u f)) (A^f) := by
  induction f with
  | zero =>
    apply LinearMap.ext
    rintro ⟨x,v⟩
    simp [block_apply, M]
  | succ f ih =>
    apply LinearMap.ext
    rintro ⟨x,v⟩
    rw [pow_succ']
    change block u b A (((block u b A)^f) (x,v)) = _
    rw [ih, block_apply, block_apply, block_apply,
      smul_add, smul_smul, pow_succ' u, M_succ, pow_succ' A]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul, add_assoc]
    rfl

theorem cocycle (u : R) (b : V →ₗ[R] W) {A : Module.End R V} {f : ℕ} (hA : A^f = 1)
    (x : W) (v : V) :
    ((block u b A)^f) (x,v) = (u^f • x + b (M A u f v), v) := by
  rw [block_pow, hA, block_apply]
  rfl

end DucciIIICocycle
