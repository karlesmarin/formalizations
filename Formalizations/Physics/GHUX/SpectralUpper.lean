/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralForm

/-!
# Rational spectral windows. Second double level

Signs of the polynomial without insertions are certified on the real box. The identity that is
homogeneous in 6−5t and 5t−2 is proved by algebra, and the vertices of each integer tensor are
checked in the Lean kernel.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Gap
open GHUX.Spectral

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutC2 (p : Parameters) (hp : Box p) :
    0 < base p (1243/1000*p.t) := by
  let cs := [
    value p (-122120665188187479) 42525750168912 178617111441515700 10175826549937500 (-8407033061997500) (-61364635039600),
    value p (-654043379738481003) 212628750844560 598535309017498500 31702684299812500 (-41268107371992500) (-184093905118800),
    value p (-1045615171575051585) 297680251182384 685765137726289900 32877888949812500 (-57315115557992500) (-184093905118800),
    value p (-547713057159887661) 127577250506736 265846940150307100 11351031199937500 (-24454041247997500) (-61364635039600)]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (1600000000000000000000:ℝ)*(base p (1243/1000*p.t)) =
      p.t^4 * form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 1600000000000000000000 by norm_num)
  rw [he]
  exact mul_pos (pow_pos hp.tpos 4) hpos

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutD2 (p : Parameters) (hp : Box p) :
    0 < base p (1243/1000*p.t+8/1000) := by
  let cs := [
    value p (-1849568897573953339) 642950927959312 696822101596305700 39574030164937500 (-9582961206597500) (-238985544575600),
    value p (-26599551801577073371) 9018281418703504 9658298681526336900 539228021594062500 (-157569120863762500) (-3228731869242000),
    value p (-159708896741938178547) 52454886488177552 55500729304701589700 3030388142679187500 (-1089215525707167500) (-17954594603866800),
    value p (-518733144033173530475) 163595429033108880 171177528412978930500 9077482298175812500 (-4083099291927032500) (-53087758409925200),
    value p (-985317896063172520745) 295024593802201520 306237130223734559500 15632855739618812500 (-8905314229584752500) (-89997065086360400),
    value p (-1097529879483135591897) 307638644301724976 318767748493690661100 15498992440546187500 (-11203959697621847500) (-87598309235655600),
    value p (-666466332110141957033) 171919822904898992 179495344486822738700 8215756059953062500 (-7456630242398122500) (-45482976236019600),
    value p (-171024448097102487521) 39789899369700016 42326450528659265100 1802871212099937500 (-2016114848483997500) (-9758821955999600)]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (16000000000000000000000000:ℝ)*(base p (1243/1000*p.t+8/1000)) =
      form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 16000000000000000000000000 by norm_num)
  rw [he]
  exact hpos

end GHUX.Spectral.Gap
