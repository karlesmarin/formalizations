/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Krylov
public import Formalizations.Physics.GHUX.SmithNetwork
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Free factorization and observability of the network

For a rectangular real D the first block of columns of H is solved at positive transfer. The
matrix C with sources on both sides and the stacked matrix of all the powers of DDᵀ are deduced.
The half-plane is not yet used, nor is any hypothesis made about a measure.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Observability
open Matrix
open scoped ComplexConjugate

open GHUX.Sector GHUX.Smith
open scoped ComplexOrder
variable {L R S T E : Type*} [DecidableEq L] [DecidableEq R]
variable {x : ℝ}

def embed (e : E → L) : E → L ⊕ R := fun i => Sum.inl (e i)

def columns (D : Matrix L R ℝ) (x : ℝ) :=
  fromRows ((Real.sqrt x : ℂ) • (1 : Matrix L L ℂ)) (liftReal D)ᴴ

theorem pick_embed (e : E → L) :
    pick (embed (R := R) e) = fromRows (pick e) (0 : Matrix R E ℂ) := by
  ext i j
  cases i <;> simp [pick,embed,Matrix.one_apply]

theorem bare_blocks (D : Matrix L R ℝ) (x : ℝ) :
    liftReal (bare D x) = fromBlocks ((Real.sqrt x : ℂ) • (1 : Matrix L L ℂ))
      (liftReal D) (liftReal D)ᴴ ((-(Real.sqrt x : ℂ)) • (1 : Matrix R R ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [bare,bipartite,liftReal,Matrix.one_apply,
    apply_ite Complex.ofReal]

variable [Fintype L] [Fintype R]

def gramD (D : Matrix L R ℝ) := liftReal D * (liftReal D)ᴴ

omit [DecidableEq L] [DecidableEq R] in
theorem gramD_pos (D : Matrix L R ℝ) : (gramD D).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

theorem bare_columns (D : Matrix L R ℝ) (hx : 0 < x) :
    liftReal (bare D x) * columns D x =
      fromRows (translated (gramD D) x) (0 : Matrix R L ℂ) := by
  have he : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = x := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt hx.le]
  rw [bare_blocks,columns,fromBlocks_mul_fromRows,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,
    neg_smul,add_neg_cancel]
  rfl

theorem solve_columns (D : Matrix L R ℝ) (hx : 0 < x) (e : E → L) :
    liftReal (bare D x)⁻¹ * pick (embed e) =
      columns D x * (translated (gramD D) x)⁻¹ * pick e := by
  have he : liftReal (bare D x) *
      (columns D x * (translated (gramD D) x)⁻¹ * pick e) = pick (embed e) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,bare_columns D hx,fromRows_mul,
      translated_inv (gramD_pos D) hx,Matrix.zero_mul,fromRows_mul,
      Matrix.one_mul,Matrix.zero_mul,pick_embed]
  rw [← he,← Matrix.mul_assoc,mul_eq_one_comm.mp (left_bare D hx),Matrix.one_mul]

def ports (D : Matrix L R ℝ) (s : S → L) (t : T → R) :=
  fromRows (pick s)ᴴ ((pick t)ᴴ * (liftReal D)ᴴ)

theorem port_columns (D : Matrix L R ℝ) (s : S → L) (t : T → R) (x : ℝ) :
    (pick (Sum.map s t))ᴴ * columns D x =
      fromRows ((Real.sqrt x : ℂ) • (pick s)ᴴ) ((pick t)ᴴ * (liftReal D)ᴴ) := by
  simp only [pick,conjTranspose_submatrix,conjTranspose_one,one_submatrix_mul]
  ext i j
  cases i <;> rfl

theorem field_identity (D : Matrix L R ℝ) (hx : 0 < x) (s : S → L) (t : T → R)
    (e : E → L) :
    field (bare D x) (Sum.map s t) (embed e) =
      fromRows ((Real.sqrt x : ℂ) • (pick s)ᴴ) ((pick t)ᴴ * (liftReal D)ᴴ) *
        (translated (gramD D) x)⁻¹ * pick e := by
  rw [field,← selected,Matrix.mul_assoc,solve_columns D hx,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,port_columns]

variable [Fintype E]

theorem field_readout (D : Matrix L R ℝ) (hx : 0 < x) (s : S → L) (t : T → R)
    (e : E → L) (z : E → ℂ) :
    field (bare D x) (Sum.map s t) (embed e) *ᵥ z = 0 ↔
      readout (gramD D) (ports D s t) (pick e *ᵥ z) x = 0 := by
  have hn : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  rw [field_identity D hx,← mulVec_mulVec,← mulVec_mulVec,fromRows_mulVec,smul_mulVec,
    readout,ports,fromRows_mulVec]
  simp only [funext_iff,Sum.forall,Pi.zero_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.smul_apply,smul_eq_mul,mul_eq_zero,hn,false_or]

def observability (D : Matrix L R ℝ) (s : S → L) (t : T → R) (e : E → L) :=
  stack (gramD D) (ports D s t) (pick e)

theorem field_tests (D : Matrix L R ℝ) (s : S → L) (t : T → R)
    (e : E → L) (z : E → ℂ) {u : Fin (count (gramD_pos D)) → ℝ}
    (hu : Function.Injective u) (hx : ∀ i, 0 < u i) :
    ((∀ i, field (bare D (u i)) (Sum.map s t) (embed e) *ᵥ z = 0) ↔
      ∀ y, 0 < y → field (bare D y) (Sum.map s t) (embed e) *ᵥ z = 0) ∧
    ((∀ i, field (bare D (u i)) (Sum.map s t) (embed e) *ᵥ z = 0) ↔
      observability D s t e *ᵥ z = 0) := by
  have hi := sample_tests (gramD_pos D) (ports D s t) (pick e *ᵥ z) hu hx
  have hd := forall_congr' (fun i => field_readout D (hx i) s t e z)
  have he := forall_congr' (fun y => forall_congr' (fun hy : 0 < y =>
    field_readout D hy s t e z))
  rw [hd,he,observability,stack_kernel]
  exact hi

end GHUX.Observability
