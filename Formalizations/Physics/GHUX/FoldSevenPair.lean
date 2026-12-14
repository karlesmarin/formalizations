/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldPrefix
public import Formalizations.Physics.GHUX.MuestrasBridge

/-!
# Seven equal moments inside the T12 subbox

Satisfies SevenPair without analytic hypotheses. Non-injectivity with seven arbitrary windows is
another clause and is not used here.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras
open GHUX.Spectral GHUX.Activa
noncomputable section

private theorem toBox {p : Parameters} (hp : InteriorPos p) : Box p := by
  rcases hp with ⟨f,F,t,T,q,Q,r,R,m,M,a,A,b,B⟩
  exact ⟨⟨f.le,F.le⟩,⟨t.le,T.le⟩,⟨q.le,Q.le⟩,⟨r.le,R.le⟩,⟨m.le,M.le⟩,
    ⟨a.le,A.le⟩,⟨b.le,B.le⟩⟩

private theorem coord_pos (p r : Parameters) (hq : p.q < r.q) : 0 < paramDist p r := by
  unfold paramDist
  apply add_pos_of_pos_of_nonneg _ (Real.sqrt_nonneg _)
  apply Real.sqrt_pos.mpr
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨2, Finset.mem_univ _, ?_⟩
  change 0 < (p.q - r.q)^2
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hq.ne)

/-- Hypothesis H4 of MuestrasBridge. The norm is positive because the two branches have strictly
ordered q. -/
theorem sevenPair (mmin : ℝ) (hl : 0 ≤ mmin) (hu : mmin < 1/25) :
    SevenPair mmin := by
  obtain ⟨p,r,hp,hr,hlp,hlr,hq,he⟩ := GHUX.Fold.Sec.pairAbove mmin hl hu
  refine ⟨p, ⟨toBox hp,hlp.le⟩,r,⟨toBox hr,hlr.le⟩,coord_pos p r hq,?_⟩
  intro k hk
  rw [moment_eq_activeMoment, moment_eq_activeMoment]
  exact congrFun he ⟨k,hk⟩

end
end GHUX.Muestras
