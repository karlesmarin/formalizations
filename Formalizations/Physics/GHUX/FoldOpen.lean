/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldAdjust

/-!
# Persistence of the interior of the box

The adjustment is continuous near the diagonal and keeps insertions and radicands strictly
positive. It allows imposing a prescribed lower bound for the mass.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold
open GHUX.Spectral GHUX.Spectral.Parameters GHUX.Activa
open Topology Filter
noncomputable section

def Ready (l : ℝ) (p r : Parameters) :=
  InteriorPos p ∧ InteriorPos (lift p r) ∧ l < p.m ∧ l < r.m ∧
  0 ≤ bb p r ∧ 0 ≤ aa p r

section
variable {E : Type*} [TopologicalSpace E]
variable {p r : E → Parameters} {z : E}

theorem part_cont (cp : Regular p z) (cr : Regular r z) (hr : InteriorPos (r z))
    (k : ℕ) {g : E → ℝ} (hg : ContinuousAt g z) :
    ContinuousAt (fun x => part (p x) (r x) k (g x)) z :=
  (((cp.moment k).add ((cp.coeff k).mul hg)).sub (cr.moment k)).div
    (cr.coeff k) (factor_ne _ hr k)

theorem last_cont (cp : Regular p z) (hp : InteriorPos (p z))
    (ca : ContinuousAt (fun x => (p x).a) z) (cb : ContinuousAt (fun x => (p x).b) z) :
    ContinuousAt (fun x => last (p x)) z := by
  have hs := cp.slope (lt_trans (by norm_num : (0:ℝ) < 1/10) hp.2.2.2.2.1).ne'
  unfold last
  fun_prop

theorem adjust_cont (cp : Regular p z) (cr : Regular r z)
    (ca : ContinuousAt (fun x => (p x).a) z) (cb : ContinuousAt (fun x => (p x).b) z)
    (hp : InteriorPos (p z)) (hr : InteriorPos (r z)) :
    ContinuousAt (fun x => bb (p x) (r x)) z ∧
    ContinuousAt (fun x => aa (p x) (r x)) z := by
  have hb : ContinuousAt (fun x => bb (p x) (r x)) z :=
    part_cont cp cr hr 6 (cb.pow 2)
  have he : ContinuousAt (fun x => beta (p x) (r x)) z := hb.sqrt
  have hs := cr.slope (lt_trans (by norm_num : (0:ℝ) < 1/10) hr.2.2.2.2.1).ne'
  have hu := part_cont cp cr hr 7 (last_cont cp hp ca cb)
  refine ⟨hb,?_⟩
  unfold aa
  fun_prop

theorem ready_nhds (cp : Regular p z) (cr : Regular r z)
    (ca : ContinuousAt (fun x => (p x).a) z) (cb : ContinuousAt (fun x => (p x).b) z)
    (hp : InteriorPos (p z)) (e : r z = p z) {l : ℝ} (hl : l < (p z).m) :
    ∀ᶠ x in 𝓝 z, Ready l (p x) (r x) := by
  obtain ⟨hb,ha⟩ := adjust_cont cp cr ca cb hp (e.symm ▸ hp)
  have hb' : 0 < bb (p z) (r z) := by
    rw [e,same_b _ hp]
    exact pow_pos hp.2.2.2.2.2.2.2.2.2.2.2.2.1 _
  have ha' : 0 < aa (p z) (r z) := by
    rw [e,same_a _ hp]
    exact pow_pos (add_pos hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1) _
  have cl : Regular (fun x => lift (p x) (r x)) z :=
    ⟨cr.cf,cr.ct,cr.cq,cr.cr,cr.cm⟩
  have hl' : InteriorPos (lift (p z) (r z)) := by rwa [e,same_lift _ hp]
  have hi := cl.interior (ha.sqrt.sub hb.sqrt) hb.sqrt hl'
  have hr : l < (r z).m := by rwa [e]
  filter_upwards [cp.interior ca cb hp,hi,cp.cm.eventually (lt_mem_nhds hl),
    cr.cm.eventually (lt_mem_nhds hr),hb.eventually (lt_mem_nhds hb'),
    ha.eventually (lt_mem_nhds ha')] with x hx hy lm ln bpos apos
  exact ⟨hx,hy,lm,ln,le_of_lt bpos,le_of_lt apos⟩
end

end
end GHUX.Fold
