/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldCross
public import Mathlib.Topology.Instances.Matrix

/-!
# Continuity of the matrix readings without insertions

Directly checks the continuity of the entries of the matrix, of its powers and of the coefficients
used to adjust the insertions. The interior is stable under continuous variations.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold
open GHUX.Spectral GHUX.Spectral.Parameters GHUX.RingMatrix Matrix
open GHUX.Activa Topology Filter Set
noncomputable section

variable {E : Type*} [TopologicalSpace E]

structure Regular (p : E → Parameters) (z : E) : Prop where
  cf : ContinuousAt (fun x => (p x).f) z
  ct : ContinuousAt (fun x => (p x).t) z
  cq : ContinuousAt (fun x => (p x).q) z
  cr : ContinuousAt (fun x => (p x).r) z
  cm : ContinuousAt (fun x => (p x).m) z

variable {p : E → Parameters} {z : E}

namespace Regular

theorem couplings (e : Regular p z) (i : Fin 7) (j : Fin 6) :
    ContinuousAt (fun x => coupling (p x).m (p x).t (p x).q (p x).r i j) z := by
  obtain ⟨cf,ct,cq,cr,cm⟩ := e
  fin_cases i <;> fin_cases j <;>
    simp only [coupling,of_apply,bond,GHUX.Sparse.value,Option.getD] <;> fun_prop

theorem phys (e : Regular p z) :
    ContinuousAt (fun x => (clean (p x)).physical) z := by
  have cf := e.cf
  have hv : ContinuousAt (fun x => (clean (p x)).unitMatrix) z := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    rcases i with i|i <;> rcases j with j|j
    · exact continuousAt_const
    · exact e.couplings i j
    · exact e.couplings j i
    · exact continuousAt_const
  exact cf.ofReal.smul hv

theorem moment (e : Regular p z) (k : ℕ) :
    ContinuousAt (fun x => (clean (p x)).activeMoment k) z := by
  have ct := (e.phys.pow 2).pow k
  have atν := continuousAt_pi.mp (continuousAt_pi.mp ct (Sum.inl 0)) (Sum.inl 0)
  exact (Complex.continuous_re.continuousAt).comp atν

theorem coeff (e : Regular p z) (k : ℕ) :
    ContinuousAt (fun x => factor (p x) k) z := by
  obtain ⟨cf,ct,cq,cr,cm⟩ := e
  unfold factor
  fun_prop

theorem slope (e : Regular p z) (hq : (p z).q ≠ 0) :
    ContinuousAt (fun x => Fold.slope (p x).q (p x).r (p x).m (p x).t) z := by
  obtain ⟨cf,ct,cq,cr,cm⟩ := e
  unfold Fold.slope
  fun_prop (disch := assumption)

end Regular

theorem inside {f : E → ℝ} {a b : ℝ} (hc : ContinuousAt f z)
    (h : a < f z ∧ f z < b) : ∀ᶠ x in 𝓝 z, a < f x ∧ f x < b :=
  hc.eventually (Ioo_mem_nhds h.1 h.2)

namespace Regular

theorem interior (e : Regular p z)
    (ca : ContinuousAt (fun x => (p x).a) z) (cb : ContinuousAt (fun x => (p x).b) z)
    (h : InteriorPos (p z)) : ∀ᶠ x in 𝓝 z, InteriorPos (p x) := by
  rcases h with ⟨f,F,t,T,q,Q,r,R,m,M,a,A,b,B⟩
  filter_upwards [inside e.cf ⟨f,F⟩,inside e.ct ⟨t,T⟩,inside e.cq ⟨q,Q⟩,inside e.cr ⟨r,R⟩,
    inside e.cm ⟨m,M⟩,inside ca ⟨a,A⟩,inside cb ⟨b,B⟩] with x hf ht hq hr hm ha hb
  exact ⟨hf.1,hf.2,ht.1,ht.2,hq.1,hq.2,hr.1,hr.2,hm.1,hm.2,ha.1,ha.2,hb⟩

end Regular

end
end GHUX.Fold
