/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralForm

/-!
# Rational spectral windows. First double level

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
theorem cutC1 (p : Parameters) (hp : Box p) :
    0 < base p (-(3226/1000)*p.t) := by
  let cs := [
    value p (-12792714281413803) 7291632948688 12950888838209300 944867188718750 (-287794687548750) (-7221014127800),
    value p (-55118820640310471) 36458164743440 30093576377606500 2467769028656250 (-1348710761146250) (-21663042383400),
    value p (-57086650082337645) 51041430640816 24222891891705100 2100936491156250 (-1834037459646250) (-21663042383400),
    value p (-20593850082391377) 21874898846064 7080204352307900 578034651218750 (-773121386048750) (-7221014127800)]
  have hpos : 0 < form (6-5*p.t) (5*p.t-2) cs := by
    apply strict hp cs (by simp [cs])
    unfold cs
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    refine List.forall_mem_cons.2 ⟨vertex hp (by unfold corners; decide +kernel), ?_⟩
    simp
  have he : (50000000000000000000:ℝ)*(base p (-(3226/1000)*p.t)) =
      p.t^4 * form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 50000000000000000000 by norm_num)
  rw [he]
  exact mul_pos (pow_pos hp.tpos 4) hpos

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cutD1 (p : Parameters) (hp : Box p) :
    0 < base p (-(3226/1000)*p.t+8/1000) := by
  let cs := [
    value p (-113088108474888693) 64275149571888 38105390386704300 2767288516218750 (-360691540648750) (-21187317423800),
    value p (-1546310001243710737) 923179003331696 496541792825343100 36850013388281250 (-5724000535531250) (-290376429725000),
    value p (-8685480530790991349) 5514046873260848 2631897024372320300 200557148998343750 (-38272285959933750) (-1640227128509400),
    value p (-25826007766007501625) 17707275630414320 7306073857731089500 574507526344156250 (-139230301053766250) (-4931855576002600),
    value p (-43682019708713471415) 32948059160740880 11429170312238030500 930177711910656250 (-295957108476426250) (-8506659729628200),
    value p (-41961428217117074139) 35476417777737424 10119903005398098900 848553005066843750 (-364692120202673750) (-8420404237987800),
    value p (-21374827157800249951) 20456674201592208 4775832897807911300 403546295502781250 (-238891851820111250) (-4441063304937800),
    value p (-4615002423154521307) 4876182973682384 952486968850434900 77137900128718750 (-63835516005148750) (-966501236783800)]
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
  have he : (500000000000000000000000:ℝ)*(base p (-(3226/1000)*p.t+8/1000)) =
      form (6-5*p.t) (5*p.t-2) cs := by
    simp only [cs,form,List.length_cons,List.length_nil,base,value,tensor,
      Parameters.N,Parameters.D,Parameters.F,Parameters.I,Parameters.P,
      Parameters.Q,Parameters.R,Parameters.A,Parameters.h]
    push_cast
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 500000000000000000000000 by norm_num)
  rw [he]
  exact hpos

end GHUX.Spectral.Gap
