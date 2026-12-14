/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralWeyl
public import Mathlib.Order.Preorder.Finite

/-!
# Interlacing the list of roots with the spectral basis

All the roots are recognized by obtaining as many distinct witnesses as rows, and the ordered
values are related to the polynomial and to each trace. The identity of the traces admits
multiplicities.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Weyl
open Matrix Unitary
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {n : ℕ}

theorem roots (hA : A.IsHermitian) (hn : Fintype.card ι = n) :
    A.charpoly.roots =
      Multiset.map (fun i => (levels hA hn i : ℂ)) Finset.univ.val := by
  subst n
  exact hA.roots_charpoly_eq_eigenvalues₀

theorem recognize (hA : A.IsHermitian) (hn : Fintype.card ι = n)
    (x : Fin n → ℝ) (hx : StrictAnti x)
    (hv : ∀ i, A.charpoly.eval (x i:ℂ) = 0) : levels hA hn = x := by
  have he (i : Fin n) : ∃ j, levels hA hn j = x i := by
    have hh := (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr (hv i)
    rw [roots hA hn,Multiset.mem_map] at hh
    obtain ⟨j,_,hj⟩ := hh
    exact ⟨j,Complex.ofReal_injective hj⟩
  choose f hf using he
  have hm : StrictMono f := by
    intro i j hij
    by_contra! h
    have h' := ordered hA hn h
    rw [hf,hf] at h'
    exact (hx hij).not_ge h'
  rw [hm.eq_id] at hf
  exact funext hf

private theorem trace_power (hA : A.IsHermitian) (k : ℕ) :
    (A^k).trace = ∑ i, (hA.eigenvalues i:ℂ)^k := by
  conv_lhs =>
    rw [hA.spectral_theorem,← map_pow,conjStarAlgAut_apply,trace_mul_comm,← mul_assoc]
  simp [diagonal_pow]

theorem power_sum (hA : A.IsHermitian) (hn : Fintype.card ι = n) (k : ℕ) :
    (A^k).trace = ∑ i, (levels hA hn i : ℂ)^k := by
  subst n
  rw [trace_power hA]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
    (fun i => (hA.eigenvalues₀ i:ℂ)^k)

theorem gram_eigen (hA : A.IsHermitian) (hn : Fintype.card ι = n) (i : Fin n) :
    A.charpoly.eval (levels hA hn i : ℂ) = 0 := by
  apply (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp
  rw [roots hA hn]
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem scaled_roots (hA : A.IsHermitian) (hn : Fintype.card ι = n) (c : ℂ) :
    (c • A).charpoly.roots =
      Multiset.map (fun i => c * (levels hA hn i : ℂ)) Finset.univ.val := by
  let t (i : ι) := c * (hA.eigenvalues i:ℂ)
  have he : c • diagonal (RCLike.ofReal ∘ hA.eigenvalues : ι → ℂ) = diagonal t := by
    ext i j
    by_cases hij : i = j <;> simp [hij,t]
  have hc : (c • A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i)) := by
    conv_lhs =>
      rw [hA.spectral_theorem,← map_smul,he,conjStarAlgAut_apply,charpoly_mul_comm,
        ← mul_assoc]
    simp [charpoly_diagonal]
  have hr : (c • A).charpoly.roots = Multiset.map (c * ·) A.charpoly.roots := by
    rw [hc,Polynomial.roots_prod,hA.roots_charpoly_eq_eigenvalues]
    · simp
      rfl
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hr,roots hA hn,Multiset.map_map]
  rfl

end GHUX.Spectral.Weyl
