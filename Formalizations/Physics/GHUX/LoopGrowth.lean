/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopNominal

/-!
# Numerator of the derivative of the cosine ratio

The numerator of degree 130 is constructed with integer polynomial arithmetic. Its sign is
certified on the two intervals of the example.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

namespace Poly

def cosineTop (a b c : P) := plus (prod b b) (minus (plus (prod a a) (prod c c)))
def cosineBot (a c : P) := mulC 2 (prod a c)
def wr (n d : P) := plus (prod (slope n) d) (minus (prod n (slope d)))
def growth (a b c : P) := wr (cosineTop a b c) (cosineBot a c)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem lowGrowth :
    certificate 243049 256036 10000000000000000000000000000000000
      (growth aList bList cList) = true := by decide +kernel

theorem highGrowth :
    certificate 1681 3249 250000 (growth aList bList cList) = true := by decide +kernel

end Poly
end GHUX.Loop
