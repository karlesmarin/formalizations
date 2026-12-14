/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.AnalyticMinor
public import Formalizations.Physics.GHUX.Sector

/-!
# Real orders of complex germs and matrices

The additivity of the order is proved for products of real-variable complex-valued functions, its
invariance under conjugation and the analytic division by a germ of finite lesser or equal order.
The matrix operations needed for the local Smith exponents are prepared.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Smith
open Matrix Filter
open scoped Topology ComplexConjugate

variable {S E I R : Type*} {x : ℝ} {f g : ℝ → ℂ}

theorem analytic_conj (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => conj (f y)) x :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hf

theorem order_conj (hf : AnalyticAt ℝ f x) :
    analyticOrderAt (fun y => conj (f y)) x = analyticOrderAt f x := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt (analytic_conj hf),natCast_le_analyticOrderAt hf]
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨_,analytic_conj hg,?_⟩
    filter_upwards [he] with y hy
    simpa [Complex.real_smul] using congrArg (conj : ℂ → ℂ) hy
  · rintro ⟨g,hg,he⟩
    refine ⟨_,analytic_conj hg,?_⟩
    filter_upwards [he] with y hy
    simp [hy,Complex.real_smul]

theorem order_mul (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    analyticOrderAt (fun y => f y*g y) x = analyticOrderAt f x + analyticOrderAt g x := by
  by_cases hu : analyticOrderAt f x = ⊤
  · rw [hu,top_add]
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [analyticOrderAt_eq_top.mp hu] with y hy
    rw [hy,zero_mul]
  by_cases hv : analyticOrderAt g x = ⊤
  · rw [hv,add_top]
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [analyticOrderAt_eq_top.mp hv] with y hy
    rw [hy,mul_zero]
  have ha := (Nat.cast_analyticOrderNatAt hu).symm
  have hb := (Nat.cast_analyticOrderNatAt hv).symm
  obtain ⟨u,hfu,hux,heu⟩ := hf.analyticOrderAt_eq_natCast.mp ha
  obtain ⟨v,hgv,hvx,hev⟩ := hg.analyticOrderAt_eq_natCast.mp hb
  rw [ha,hb,← Nat.cast_add]
  apply (hf.mul hg).analyticOrderAt_eq_natCast.mpr
  refine ⟨_,hfu.mul hgv,mul_ne_zero hux hvx,?_⟩
  filter_upwards [heu,hev] with y hy hz
  rw [Pi.mul_apply,Pi.mul_apply,hy,hz,pow_add,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem analytic_ratio (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hu : analyticOrderAt g x ≠ ⊤) (hl : analyticOrderAt g x ≤ analyticOrderAt f x) :
    ∃ r : ℝ → ℂ, AnalyticAt ℝ r x ∧ ∀ᶠ y in 𝓝 x, f y = r y * g y := by
  have hn := (Nat.cast_analyticOrderNatAt hu).symm
  obtain ⟨v,hv,hvx,he⟩ := hg.analyticOrderAt_eq_natCast.mp hn
  obtain ⟨u,hu,hh⟩ := (natCast_le_analyticOrderAt hf).mp (hn.symm.trans_le hl)
  refine ⟨_,hu.div hv hvx,?_⟩
  filter_upwards [he,hh,hv.continuousAt.eventually_ne hvx] with y he' hh' hy
  rw [Pi.div_apply,he',hh',Complex.real_smul,Complex.real_smul]
  field_simp

theorem order_sum (a : ℕ∞) (F : ℝ → I → ℂ) (s : Finset I)
    (hf : ∀ i ∈ s, a ≤ analyticOrderAt (fun y => F y i) x) :
    a ≤ analyticOrderAt (fun y => ∑ i ∈ s, F y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact le_top.trans_eq (analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => by simp)).symm
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have ha := hf i (Finset.mem_insert_self _ _)
    have hb := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact (le_min ha hb).trans le_analyticOrderAt_add

theorem punctured (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (he : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[𝓝 x] g := by
  have h0 := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] x)
    hf.continuousAt.continuousWithinAt hg.continuousAt.continuousWithinAt he
  rw [EventuallyEq,eventually_nhdsWithin_iff] at he
  filter_upwards [he] with y hy
  by_cases hn : y = x
  · rw [hn,h0]
  exact hy hn

def Regular (F : ℝ → Matrix S E ℂ) (x : ℝ) :=
  ∀ i j, AnalyticAt ℝ (fun y => F y i j) x

namespace Regular

variable {F : ℝ → Matrix S E ℂ} {A : ℝ → Matrix S S ℂ}

theorem minor (hf : Regular F x) (i : I → S) (j : R → E) :
    Regular (fun y => (F y).submatrix i j) x := fun _ _ => hf _ _

theorem adj (hf : Regular F x) : Regular (fun y => (F y)ᴴ) x :=
  fun i j => analytic_conj (hf j i)

theorem product [Fintype E] {G : ℝ → Matrix E I ℂ} (hf : Regular F x)
    (hg : Regular G x) : Regular (fun y => F y*G y) x := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hf i k).mul (hg k j)

theorem plus {G : ℝ → Matrix S E ℂ} (hf : Regular F x) (hg : Regular G x) :
    Regular (fun y => F y+G y) x := fun i j => (hf i j).add (hg i j)

theorem const (F : Matrix S E ℂ) : Regular (fun _ => F) x := fun _ _ => analyticAt_const

variable [Fintype S] [DecidableEq S]

theorem determinant (ha : Regular A x) : AnalyticAt ℝ (fun y => (A y).det) x :=
  GHUX.AnalyticMinor.det_analytic ha

theorem adjugate (ha : Regular A x) : Regular (fun y => (A y).adjugate) x := by
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply GHUX.AnalyticMinor.det_analytic
  intro k l
  by_cases he : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne he]
    exact ha _ _

theorem inverse (ha : Regular A x) (hu : IsUnit (A x).det) :
    Regular (fun y => (A y)⁻¹) x := by
  intro i j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (ha.determinant.inv hu.ne_zero).mul (ha.adjugate i j)

end Regular

end GHUX.Smith
