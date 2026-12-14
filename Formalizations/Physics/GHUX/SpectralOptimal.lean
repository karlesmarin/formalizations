/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralCore

/-!
# The two thresholds are necessary

Collisions of nine and ten traces are certified from the matrices with rational parameters on the
face m = 0. The next trace separates the points by the identification results and the preserved
prefix.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters

noncomputable section

def x (a b : ℝ) : Parameters := ⟨1000,1,3/10,2/5,0,a,b⟩
def y (a b : ℝ) : Parameters := ⟨1000,1,2/5,3/10,0,a,b⟩

private theorem differ (a b c d : ℝ) : x a b ≠ y c d := by
  intro e
  have h := congrArg Parameters.q e
  norm_num [x,y] at h

theorem need_eleven :
    ∃ p q : Parameters, Box p ∧ Box q ∧ 0 < p.s ∧ 0 < q.s ∧ p.b = 0 ∧ q.b = 0 ∧
      Traces p.physical q.physical 10 ∧ ¬Traces p.physical q.physical 11 := by
  let a : ℝ := 9/10^7
  have hp : Box (x a 0) := by constructor <;> norm_num [x,a,Set.mem_Icc]
  have hq : Box (y a 0) := by constructor <;> norm_num [y,a,Set.mem_Icc]
  have hs : 0 < (x a 0).s := by norm_num [x,a,s]
  refine ⟨x a 0,y a 0,hp,hq,hs,hs,rfl,rfl,?_,fun h => differ _ _ _ _ (signed_eleven hp hq hs h)⟩
  apply (traces_iff _ _ (by decide : 10 ≤ 13)).mpr
  apply (shifted_iff (p:=x a 0) (q:=y a 0) (by decide : 10 ≤ 13) rfl hq.fpos.ne' rfl).mpr
  intro i hi
  interval_cases i <;> norm_num [center,D,F,I,N,P,Q,R,s,v,A,h,x,y,a]

theorem need_ten :
    ∃ p q : Parameters, Box p ∧ Box q ∧ 0 < p.b ∧ 0 < q.b ∧
      Traces p.physical q.physical 9 ∧ ¬Traces p.physical q.physical 10 := by
  let a : ℝ := 9/10^7
  let b : ℝ := 16/10^7
  have hp : Box (x a b) := by constructor <;> norm_num [x,a,b,Set.mem_Icc]
  have hq : Box (y b a) := by constructor <;> norm_num [y,a,b,Set.mem_Icc]
  have hb : 0 < (x a b).b := by norm_num [x,b]
  refine ⟨x a b,y b a,hp,hq,hb,by norm_num [y,a],?_,fun h => differ _ _ _ _ (signed_ten hp hq hb h)⟩
  apply (traces_iff _ _ (by decide : 9 ≤ 13)).mpr
  apply (shifted_iff (p:=x a b) (q:=y b a) (by decide : 9 ≤ 13) rfl hq.fpos.ne' rfl).mpr
  intro i hi
  interval_cases i <;> norm_num [center,D,F,I,N,P,Q,R,s,v,A,h,x,y,a,b]

end
end Parameters
end GHUX.Spectral
