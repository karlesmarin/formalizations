/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FoldBranch

/-!
# Two interior parameters with seven equal moments

Closes PrefixFails by means of the secant solved by the intermediate value theorem and the
triangular adjustment. The pair can be chosen with both masses above any admissible lower bound.
It does not treat the integrals of windows.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Fold.Sec
open GHUX.Spectral GHUX.Activa
noncomputable section

theorem sameScale (d : ℝ) (hh : 0 < H d) :
    (1000:ℝ)^2 = (1000/Real.sqrt (H d))^2 * H d := by
  rw [div_pow, Real.sq_sqrt hh.le, div_mul_cancel₀ _ hh.ne']

theorem balance (d : ℝ) (hh : 0 < H d) (k : ℕ) {u v : ℝ} (e : v = H d ^ k * u) :
    ((1000:ℝ)^2)^k * u = ((1000/Real.sqrt (H d))^2)^k * v := by
  rw [sameScale d hh, mul_pow, e, mul_assoc]

theorem sameSeven (l m d x : ℝ) (domain : Domain l m (d,x))
    (hv : Valid (d,x)) (hf : F d (tilt x) (U d x) = 0) (hg : target d x = 0) :
    sevenPrefix (first m (d,x)) = sevenPrefix (lift (first m (d,x)) (second m (d,x))) := by
  obtain ⟨⟨hp,hr,_,_,hb,ha⟩,hh⟩ := domain
  change 0 < H d at hh
  have he := adjust _ _ hp hr hb ha
  have hq : Q d ≠ 0 := hv.1
  refine matching _ _ hp hr ?_ ?_ ?_ ?_ ?_ he.1 he.2
  · change (1000:ℝ)^2 * m^2 = (1000/Real.sqrt (H d))^2 * (m*Real.sqrt (H d))^2
    rw [sameScale d hh, mul_pow, Real.sq_sqrt hh.le]
    ring
  · change (1000:ℝ)^2 * (1/16+(1/8)^2) =
      (1000/Real.sqrt (H d))^2 * (1/16+(Q d/8)^2)
    rw [sameScale d hh,q_scale]
    ring
  · unfold z0
    rw [nsquare _ _ hp,vsquare _ _ hr]
    apply balance d hh 2
    have e := match₀ d (tilt x) (U d x) hq
    rw [scale₀,scale₀] at e
    change W₀ (Q d/8) (R d (tilt x)/4) (V d (tilt x) (U d x)) =
      H d^2 * W₀ (1/8) (1/4) (U d x)
    linear_combination e/256
  · unfold z1
    rw [nsquare _ _ hp,vsquare _ _ hr]
    apply balance d hh 3
    have e := match₁ d (tilt x) (U d x) hq hf
    rw [scale₁,scale₁] at e
    change W₁ (Q d/8) (R d (tilt x)/4) (V d (tilt x) (U d x)) =
      H d^3 * W₁ (1/8) (1/4) (U d x)
    linear_combination e/4096
  · unfold z2
    rw [nsquare _ _ hp,vsquare _ _ hr]
    apply balance d hh 4
    have e := match₂ d (tilt x) (U d x) hg
    rw [scale₂,scale₂] at e
    change W₂ (Q d/8) (R d (tilt x)/4) (V d (tilt x) (U d x)) =
      H d^4 * W₂ (1/8) (1/4) (U d x)
    linear_combination e/65536

theorem pairAbove (l : ℝ) (hl : 0 ≤ l) (hu : l < 1/25) :
    ∃ p r : Parameters, InteriorPos p ∧ InteriorPos r ∧ l < p.m ∧ l < r.m ∧
      p.q < r.q ∧ sevenPrefix p = sevenPrefix r := by
  let m := (l+1/25)/2
  have h1 : 0 < m := by unfold m; linarith
  have h2 : m < 1/25 := by unfold m; linarith
  have h3 : l < m := by unfold m; linarith
  obtain ⟨d,x,hd,_,hD,hv,hf,hg⟩ := cross (domain_nhds l m h1 h2 h3)
  refine ⟨first m (d,x),lift (first m (d,x)) (second m (d,x)),
    hD.1.1,hD.1.2.1,hD.1.2.2.1,hD.1.2.2.2.1,?_,sameSeven l m d x hD hv hf hg⟩
  change (1:ℝ)/8 < (1+d)/8
  linarith

end
end GHUX.Fold.Sec

namespace GHUX.Activa

/-- Seven consecutive active moments do not separate two interior points.
The coordinate q distinguishes them. -/
theorem prefix_fails : PrefixFails := by
  obtain ⟨p,r,hp,hr,_,_,hlt,he⟩ := GHUX.Fold.Sec.pairAbove 0 le_rfl (by norm_num)
  exact ⟨p,r,hp,hr,fun h => hlt.ne (congrArg (fun x => x.q) h),he⟩

end GHUX.Activa
