/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralForm

/-!
# Rational spectral windows. Regions between levels and upper end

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
theorem cutM (p : Parameters) (hp : Box p) :
    base p (0) < 0 := by
  let cs := [
    value p 1639000 (-640) 10400 750 (-25) (-4),
    value p 8451000 (-3200) 32800 2500 (-75) (-12),
    value p 12753000 (-4480) 36000 2750 (-75) (-12),
    value p 6453000 (-1920) 13600 1000 (-25) (-4)]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (1000000:ℝ)* -(base p (0)) =
      p.t^4 * form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  rw [← neg_pos]
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 1000000 by norm_num)
  rw [he]
  exact mul_pos (pow_pos hp.tpos 4) hpos

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutM1a (p : Parameters) (hp : Box p) :
    base p (p.t/10) < 0 := by
  let cs := [
    value p 231782708625 (-89631984) 1667410500 117253125 (-3890125) (-635204),
    value p 1199247935925 (-448159920) 5288073300 387764375 (-11510575) (-1905612),
    value p 1819669325175 (-627423888) 5827996700 423769375 (-11350775) (-1905612),
    value p 923909685075 (-268895952) 2207333900 153258125 (-3730325) (-635204)]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (160000000000:ℝ)* -(base p (p.t/10)) =
      p.t^4 * form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  rw [← neg_pos]
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 160000000000 by norm_num)
  rw [he]
  exact mul_pos (pow_pos hp.tpos 4) hpos

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutM2 (p : Parameters) (hp : Box p) :
    base p (3*p.t) < 0 := by
  let cs := [
    value p 64099750 (-19360) (-147400) (-4125) 245 44,
    value p 357282750 (-96800) (-525800) (-6875) 675 132,
    value p 603578250 (-135520) (-627000) (-1375) 615 132,
    value p 325883250 (-58080) (-248600) 1375 185 44]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (16000000:ℝ)* -(base p (3*p.t)) =
      p.t^4 * form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  rw [← neg_pos]
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 16000000 by norm_num)
  rw [he]
  exact mul_pos (pow_pos hp.tpos 4) hpos

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutM2a (p : Parameters) (hp : Box p) :
    base p (7/2*p.t) < 0 := by
  let cs := [
    value p 204561975 (-59536) 847900 56425 (-2001) (-244),
    value p 1150812275 (-297680) 3068300 205875 (-6955) (-732),
    value p 1967757825 (-416752) 3690500 242475 (-7907) (-732),
    value p 1069136325 (-178608) 1470100 93025 (-2953) (-244)]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (51200000:ℝ)* -(base p (7/2*p.t)) =
      p.t^4 * form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  rw [← neg_pos]
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 51200000 by norm_num)
  rw [he]
  exact mul_pos (pow_pos hp.tpos 4) hpos

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutTop (p : Parameters) (hp : Box p) :
    0 < base p (5*p.t) := by
  let cs := [
    value p 585969750 (-153760) (-5251400) (-236375) 9375 1364,
    value p 3375752750 (-768800) (-19709800) (-755625) 29825 4092,
    value p 5946908250 (-1076320) (-24211000) (-802125) 31525 4092,
    value p 3280133250 (-461280) (-9752600) (-282875) 11075 1364]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (16000000:ℝ)*(base p (5*p.t)) =
      p.t^4 * form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 16000000 by norm_num)
  rw [he]
  exact mul_pos (pow_pos hp.tpos 4) hpos

end GHUX.Spectral.Gap
