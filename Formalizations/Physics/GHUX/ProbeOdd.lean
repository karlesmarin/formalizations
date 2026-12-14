/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeEven

/-!
# Reconstruction with the two odd readings

In the normalized odd readings the insertions are solved for one after the other. The exterior
product is also expressed in the symmetric coordinates X, Y, Z that control the even readings.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

def signed11 (p : Point) := p.b
def signed13 (momentRatio : Point → ℝ) (p : Point) :=
  4*p.a + 2*p.b*momentRatio p + p.b^3

theorem signedReadout {c : Cost Point} {momentRatio : Point → ℝ}
    (h : Known c momentRatio) (l11 : Known c signed11) (l13 : Known c (signed13 momentRatio)) :
    Known c a ∧ Known c b := by
  have kb : Known c b := l11
  let kc := Known.const c
  have correction := (((kc 2).mul kb).mul h).add (kb.pow 3)
  have out := ((l13.sub correction).mul (kc (1/4))).replace
    (b := a) (fun p => by simp only [signed13]; ring)
  exact ⟨out,kb⟩

theorem coordinates (p : Point) :
    p.a^2 = p.Y+p.X-2*p.Z ∧ p.a*p.b = p.Z-p.X ∧ p.b^2 = p.X := by
  unfold X Y Z s
  constructor
  · ring
  exact ⟨by ring,rfl⟩

end
end GHUX.Probe
