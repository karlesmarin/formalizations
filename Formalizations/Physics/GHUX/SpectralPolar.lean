/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralScale

/-!
# Control of signs by rational polarization

In each coefficient of the expansion in t the two occurrences of q and of r are separated. The
polarized function is affine in each of the five entries after rescaling q, r and m². The 32
integer vertices suffice for strict positivity on the closed box.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Gap

open GHUX.Spectral

def corners (a b c d e f : ℤ) : Prop :=
  ∀ i j k l m : Bool,
    let x : ℤ := if i then 1 else 4
    let y : ℤ := if j then 1 else 4
    let u : ℤ := if k then 2 else 5
    let v : ℤ := if l then 2 else 5
    let n : ℤ := if m then 0 else 1
    0 < a + b*n + c*(x*y+u*v) + d*(x+y)*(u+v) + e*(x*y*u*v) + f*n*u*v

noncomputable def tensor (a b c d e f : ℤ) (x y u v n : ℝ) :=
  a + b*n + c*(x*y+u*v) + d*(x+y)*(u+v) + e*(x*y*u*v) + f*n*u*v

noncomputable def value (p : Parameters) (a b c d e f : ℤ) :=
  tensor a b c d e f (10*p.q) (10*p.q) (10*p.r) (10*p.r) (625*p.N)

private theorem axis {u v : ℤ} {x : ℝ} (hx : x ∈ Set.Icc (u:ℝ) (v:ℝ)) (huv : u < v)
    (g : ℝ → ℝ)
    (ha : ((v:ℝ)-u)*g x = (v-x)*g u+(x-u)*g v)
    (h : ∀ i : Bool, 0 < g ((if i then u else v : ℤ):ℝ)) : 0 < g x := by
  have iv : (u:ℝ) < v := by exact_mod_cast huv
  have h₀ : 0 < g u := h true
  have h₁ : 0 < g v := h false
  rcases eq_or_lt_of_le hx.1 with h'|h'
  · exact h' ▸ h₀
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr iv.le)
  rw [ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) h₀.le)
    (mul_pos (sub_pos.mpr h') h₁)

theorem vertex {p : Parameters} (hp : Box p) {a b c d e f : ℤ}
    (h : corners a b c d e f) : 0 < value p a b c d e f := by
  have hq : 10*p.q ∈ Set.Icc ((1:ℤ):ℝ) ((4:ℤ):ℝ) := by
    norm_num [Set.mem_Icc]
    constructor <;> linarith only [hp.q.1,hp.q.2]
  have hr : 10*p.r ∈ Set.Icc ((2:ℤ):ℝ) ((5:ℤ):ℝ) := by
    norm_num [Set.mem_Icc]
    constructor <;> linarith only [hp.r.1,hp.r.2]
  have hn : 625*p.N ∈ Set.Icc ((0:ℤ):ℝ) ((1:ℤ):ℝ) := by
    norm_num [Set.mem_Icc,Parameters.N]
    constructor <;> nlinarith only [hp.m.1,hp.m.2]
  refine axis hq (by decide)
    (fun w => tensor a b c d e f w (10*p.q) (10*p.r) (10*p.r) (625*p.N))
    (by unfold tensor; ring) ?_
  intro i
  refine axis hq (by decide)
    (fun w => tensor a b c d e f ((if i then 1 else 4 : ℤ):ℝ) w (10*p.r) (10*p.r) (625*p.N))
    (by unfold tensor; ring) ?_
  intro j
  refine axis hr (by decide)
    (fun w => tensor a b c d e f ((if i then 1 else 4 : ℤ):ℝ) ((if j then 1 else 4 : ℤ):ℝ) w (10*p.r) (625*p.N))
    (by unfold tensor; ring) ?_
  intro k
  refine axis hr (by decide)
    (fun w => tensor a b c d e f ((if i then 1 else 4 : ℤ):ℝ) ((if j then 1 else 4 : ℤ):ℝ) ((if k then 2 else 5 : ℤ):ℝ) w (625*p.N))
    (by unfold tensor; ring) ?_
  intro l
  refine axis hn (by decide)
    (fun w => tensor a b c d e f ((if i then 1 else 4 : ℤ):ℝ) ((if j then 1 else 4 : ℤ):ℝ) ((if k then 2 else 5 : ℤ):ℝ) ((if l then 2 else 5 : ℤ):ℝ) w)
    (by unfold tensor; ring) ?_
  intro m
  unfold tensor
  exact_mod_cast h i j k l m

end GHUX.Spectral.Gap
