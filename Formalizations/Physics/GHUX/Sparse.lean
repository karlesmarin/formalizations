/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Minors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases

/-!
# Laplace expansion for the four sparse minors

An empty cell represents zero. It is proved that the recursion that omits those cells coincides
with the ordinary determinant at every finite size. The choice of bijection in a squared minor is
also eliminated. It is not presupposed that a cell marked as present has a nonzero value.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Sparse
noncomputable section
open Matrix GHUX.Minors

variable {R : Type*} [CommRing R]

def contract : ∀ {n : ℕ}, Bool → (Fin n → Option R) → (Fin n → R) → R
  | 0, _, _, _ => 0
  | n+1, s, p, q =>
    let tail := contract (n := n) (!s) (fun j => p j.succ) (fun j => q j.succ)
    match p 0 with
    | none => tail
    | some a => (if s then -a else a)*q 0 + tail

def value (p : Option R) : R := p.getD 0

def laplace : ∀ {n : ℕ}, (Fin n → Fin n → Option R) → R
  | 0, _ => 1
  | n+1, M => contract false (M 0) fun j =>
      laplace (n := n) fun i l => M i.succ (j.succAbove l)

private theorem contract_eq {n : ℕ} (s : Bool) (p : Fin n → Option R) (q : Fin n → R) :
    contract s p q = (if s then (-1:R) else 1) *
      ∑ j : Fin n, (-1 : R)^j.val * value (p j) * q j := by
  induction n generalizing s with
  | zero => simp [contract]
  | succ n ih =>
    rw [contract,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_neg_one,
      neg_mul, Finset.sum_neg_distrib]
    cases s <;> cases p 0 <;> simp [value,add_comm]

theorem laplace_eq_det {n : ℕ} (M : Fin n → Fin n → Option R) :
    laplace M = (Matrix.of fun i j => value (M i j)).det := by
  induction n with
  | zero => rw [laplace,Matrix.det_fin_zero]
  | succ n ih =>
    rw [laplace,Matrix.det_succ_row_zero,contract_eq]
    simp only [Bool.false_eq_true,ite_false,one_mul,Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (ih _)

/-- Evaluation on lists removes iterated successor embeddings before kernel reduction. -/
def scan {α : Type*} (p : α → Option R) : Bool → List α → (ℕ → R) → R
  | _, [], _ => 0
  | s, c :: cs, q =>
    let tail := scan p (!s) cs (fun j => q (j+1))
    match p c with
    | none => tail
    | some a => (if s then -a else a)*q 0 + tail

def listed {α : Type*} (M : α → α → Option R) : List α → List α → R
  | [], _ => 1
  | i :: is, cs => scan (M i) false cs fun j => listed M is (cs.eraseIdx j)

private theorem scan_eq {α : Type*} {n : ℕ} (p : α → Option R) (s : Bool)
    (f : Fin n → α) (q : ℕ → R) :
    scan p s (List.ofFn f) q = contract s (fun j => p (f j)) (fun j => q j.val) := by
  induction n generalizing s q with
  | zero => rw [List.ofFn_zero,scan,contract]
  | succ n ih =>
    rw [List.ofFn_succ,scan,contract]
    rw [ih]
    rfl

private theorem drop_ofFn {α : Type*} {n : ℕ} (f : Fin (n+1) → α) (j : Fin (n+1)) :
    (List.ofFn f).eraseIdx j.val = List.ofFn (fun l => f (j.succAbove l)) := by
  induction n with
  | zero => fin_cases j; simp
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [List.ofFn_succ]; rfl
    | succ k =>
      rw [List.ofFn_succ,Fin.val_succ,List.eraseIdx_cons_succ,ih,List.ofFn_succ]
      simp only [Fin.succ_succAbove_zero,Fin.succ_succAbove_succ]

theorem via_lists {α : Type*} {n : ℕ} (M : α → α → Option R) (a b : Fin n → α) :
    laplace (fun i j => M (a i) (b j)) = listed M (List.ofFn a) (List.ofFn b) := by
  induction n with
  | zero => rw [List.ofFn_zero,listed,laplace]
  | succ n ih =>
    rw [List.ofFn_succ,listed,scan_eq,laplace]
    congr 1
    funext j
    rw [drop_ofFn]
    exact ih _ _

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem square_reindex (C : Matrix ι ι ℂ) (s t : Finset ι) {n : ℕ}
    (ρ : Fin n ≃ ↥sᶜ) (κ : Fin n ≃ ↥tᶜ) :
    minor C s t ^ 2 =
      (C.submatrix (fun i => (ρ i).val) (fun j => (κ j).val)).det ^ 2 := by
  let B := C.submatrix (Subtype.val : ↥sᶜ → ι) (Subtype.val : ↥tᶜ → ι)
  let e := ρ.symm.trans κ
  have he := Fintype.card_congr e
  have hp := (equal_sides B (Fintype.equivOfCardEq he)).symm.trans (equal_sides B e)
  have hn := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hp
  rw [minor,dite_eq_left he]
  change (B.submatrix id (Fintype.equivOfCardEq he)).det ^ 2 = _
  rw [hn,← det_submatrix_equiv_self ρ]
  congr 2
  ext i j
  simp [B,e]

def indexing {n : ℕ} (s : Finset ι) (f : Fin n → ι)
    (h : ∀ i, f i ∉ s) (hi : Function.Injective f) (hn : Fintype.card ι - s.card = n) :
    Fin n ≃ ↥sᶜ :=
  Equiv.ofBijective (fun i => ⟨f i,Finset.mem_compl.mpr (h i)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ he => hi (congrArg Subtype.val he),by
        rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,hn]⟩)

end
end GHUX.Sparse
