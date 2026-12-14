/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralForm

/-!
# Rational spectral windows. Lower threshold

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
theorem cutB0 (p : Parameters) (hp : Box p) :
    0 < base p (1/56-p.A) := by
  let cs := [
    value p 16824845803458440621875 603002473595950511888 (-17603118304338017500) (-236616973076371125000) 9461594825109245000 1577239400068686368,
    value p 168292833843253220218750 6031615164942195412640 (-178939680969973455000) (-2366400865550447250000) 94594352663105890000 16032995414909621568,
    value p 757881573092865679984375 27162475579648305970640 (-821710295430463267500) (-10652330200988604625000) 425553490899064185000 73625242470569508768,
    value p 2024351179877817458625000 72552746286820977717120 (-2245278543822475700000) (-28428294989744951000000) 1134417793397670040000 201176957526493822720,
    value p 3554025076308784690593750 127376258734906843310880 (-4044077705243074555000) (-49827024630287280250000) 1984414669984355210000 362349362389779480128,
    value p 4289468090948691005512500 153734536379601085637568 (-5019266023231853050000) (-59961866469124595500000) 2380142780576337420000 449726235681574033280,
    value p 3609245298918790346593750 129355351513249446021920 (-4350086037232286715000) (-50208113770648944250000) 1982325605144549770000 389767708936012889664,
    value p 2094288125938418098625000 75059286433632904654720 (-2601751642781282740000) (-28910813674310967000000) 1132006491243286680000 233116947193202933504,
    value p 803832087606158467984375 28809342019804719492560 (-1028893977052164387500) (-10968670164318428625000) 424174443779777145000 92188900343873929120,
    value p 184807298414403780218750 6623493575172231483040 (-243319900988804815000) (-2479308444904303250000) 94176099124300130000 21801463128596911424,
    value p 19400451930409534221875 695312197185877706512 (-26184658532062817500) (-253928704315635125000) 9407712371844605000 2346145404472828448]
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
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (394764537036800000000000000:ℝ)*(base p (1/56-p.A)) =
      form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 394764537036800000000000000 by norm_num)
  rw [he]
  exact hpos

end GHUX.Spectral.Gap
