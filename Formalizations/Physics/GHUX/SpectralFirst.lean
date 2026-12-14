/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralForm

/-!
# Rational spectral windows. First boundary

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
theorem cutB1 (p : Parameters) (hp : Box p) :
    base p (9/10-p.A) < 0 := by
  let cs := [
    value p 692686543735125 (-1323341456688) 2614232524500 688724231250 (-27523369250) (-4647524488),
    value p 6701626393091250 (-12803107139040) 26208102717000 6755929712500 (-269725188500) (-46592182608),
    value p 28931269144200625 (-55271678365040) 118293694834500 29682018006250 (-1182800720250) (-210299901928),
    value p 73365230022055000 (-140160439445120) 316564344540000 76905646150000 (-3053697846000) (-562781056960),
    value p 121024640035576250 (-231211252605280) 556241932737000 130138050162500 (-5133586006500) (-988874547088),
    value p 135804056788139500 (-259446556251968) 670654803150000 150329053075000 (-5860995723000) (-1192275205600),
    value p 105168710231336250 (-200919327009120) 562106536641000 120144079762500 (-4589955190500) (-999300509584),
    value p 55677174921255000 (-106368334177920) 323657770716000 65690996550000 (-2424887862000) (-575391592384),
    value p 19373366378480625 (-37011804424560) 122736865522500 23571233606250 (-821889344250) (-218198872040),
    value p 4024781181891250 (-7689134198240) 27772693821000 5029328112500 (-159701124500) (-49373677904),
    value p 382477991471125 (-730704222512) 2864452684500 486847831250 (-13253113250) (-5092360328)]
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
  have he : (3276800000000000000:ℝ)* -(base p (9/10-p.A)) =
      form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  rw [← neg_pos]
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 3276800000000000000 by norm_num)
  rw [he]
  exact hpos

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutB1a (p : Parameters) (hp : Box p) :
    base p (1-p.A) < 0 := by
  let cs := [
    value p 20255422490625 (-34569254384) 79052202500 18708453125 (-747538125) (-126483524),
    value p 194631960656250 (-332171879520) 790132265000 182803781250 (-7296151250) (-1264211624),
    value p 832739105578125 (-1421208073520) 3552712952500 799124890625 (-31824995625) (-5684340724),
    value p 2087637775875000 (-3562901804160) 9461893100000 2057517375000 (-81596695000) (-15139028960),
    value p 3394686703031250 (-5793598639840) 16527353565000 3454727156250 (-135941086250) (-26443765704),
    value p 3742596076537500 (-6387363970624) 19781928150000 3953193687500 (-153372547500) (-31651085040),
    value p 2837604346031250 (-4842844750560) 16432538845000 3123864156250 (-118210566250) (-26292062152),
    value p 1465664695875000 (-2501401080960) 9359421420000 1685445375000 (-61081815000) (-14975074272),
    value p 496016932078125 (-846535564080) 3503377912500 595604390625 (-20044175625) (-5605404660),
    value p 99961140656250 (-170600346720) 780911145000 124951781250 (-3702071250) (-1249457832),
    value p 9198970790625 (-15699576816) 79250602500 11882953125 (-280918125) (-126800964)]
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
  have he : (102400000000000000:ℝ)* -(base p (1-p.A)) =
      form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  rw [← neg_pos]
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 102400000000000000 by norm_num)
  rw [he]
  exact hpos

end GHUX.Spectral.Gap
