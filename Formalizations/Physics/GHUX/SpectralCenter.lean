/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralElimination
public import Formalizations.Physics.GHUX.SpectralParameters

/-!
# The fourteen coordinates from the thirteen rows

The evaluation of the characteristic polynomial is identified with its form centered at
z²−(4+t²). The computation starts from the matrix without scale and holds for any real choice of
the seven parameters.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
theorem centered (p : Parameters) (z : ℂ) :
    p.unitMatrix.charpoly.eval z = emit p.A p.center z := by
  rw [unitMatrix,char_listed,eliminate]
  simp only [expansion,pathC,pathA,pathB,pathD,emit,center,D,F,I,N,P,Q,R,s,v,A,h]
  push_cast
  ring

end Parameters
end GHUX.Spectral
