/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.LoopWindows

/-!
# Two loops at the nominal point

The physical positive parameter Q is expressed in GeV. The closed windows are selected by their
real endpoints in x = (Q/1000)². For any phase of the third column there is a unique pair
(Q, second phase) per window. Their bands are disjoint and the oriented turns are opposite. The
input coordinates are the three polynomials of the nominal table.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Loop

open Poly Set
noncomputable section

def scale (q : ℝ) : ℝ := (q / 1000)^2

/-- The constant shift of the third phase is a translation of the unit circle. -/
def zeroQ (q : ℝ) (v w : Circle) (δ : ℝ) : Prop :=
  ZeroAt nominal (scale q) v (w * Circle.exp (-2*δ))

theorem scale_inj {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (e : scale p = scale q) : p = q := by
  unfold scale at e
  have t : p^2 = q^2 := by linarith
  exact (sq_eq_sq₀ hp.le hq.le).mp t

variable {i j k u : ℝ}

def OnePair (i j : ℝ) : Prop :=
  ∀ (w : Circle) (δ : ℝ), ∃! p : ℝ × Circle,
    0 < p.1 ∧ scale p.1 ∈ Icc i j ∧ zeroQ p.1 p.2 w δ

theorem physical {s : ℝ} (V : Window nominal i j s) (hi : 0 < i) : OnePair i j := by
  intro w δ
  obtain ⟨⟨x,v⟩,⟨hx,z⟩,un⟩ := V.unique (w * Circle.exp (-2*δ))
  change x ∈ Icc i j at hx
  have px := hi.trans_le hx.1
  let q := 1000 * Real.sqrt x
  have pq : 0 < q := by unfold q; positivity
  have eq : scale q = x := by rw [scale, show q / 1000 = Real.sqrt x by unfold q; ring,
    Real.sq_sqrt px.le]
  refine ⟨(q,v),⟨pq, ?_, ?_⟩,?_⟩
  · exact eq.symm ▸ hx
  · change ZeroAt nominal (scale q) v _
    rw [eq]
    exact z
  · rintro ⟨r,y⟩ ⟨hr,hy,wz⟩
    have e : (scale r,y) = (x,v) := un (scale r,y) ⟨hy,wz⟩
    have ey := congrArg Prod.snd e
    exact Prod.ext (scale_inj hr pq ((congrArg Prod.fst e).trans eq.symm))
      ey

theorem disjointBands {x : ℝ} {v w : Circle} (hx : 0 < x) (z : ZeroAt nominal x v w) :
    (x ∈ Icc L M ∧ (v : ℂ).re < 0) ∨ (x ∈ Icc R S ∧ 0 < (v : ℂ).re) := by
  rcases z.location hx with low | high
  · have V := firstWindow
    exact Or.inl ⟨low, by simpa using z.band (V.aSign _ low) (V.bLarge _ low) (V.cPos _ low)⟩
  · have V := secondWindow
    exact Or.inr ⟨high, by simpa using z.band (V.aSign _ high) (V.bLarge _ high) (V.cPos _ high)⟩

theorem noRepeat {p q δ : ℝ} {v w : Circle} (hp : 0 < p) (hq : 0 < q)
    (z : zeroQ p v w δ) (z' : zeroQ q v w δ) : p = q := by
  have a := disjointBands (show 0 < scale p by unfold scale; positivity) z
  have b := disjointBands (show 0 < scale q by unfold scale; positivity) z'
  apply scale_inj hp hq
  rcases a with ⟨a,da⟩ | ⟨a,da⟩ <;> rcases b with ⟨b,db⟩ | ⟨b,db⟩
  · exact congrArg Prod.fst ((firstWindow.unique _).unique (y₁ := (scale p,v))
      (y₂ := (scale q,v)) ⟨a,z⟩ ⟨b,z'⟩)
  · exact (lt_asymm da db).elim
  · exact (lt_asymm da db).elim
  · exact congrArg Prod.fst ((secondWindow.unique _).unique (y₁ := (scale p,v))
      (y₂ := (scale q,v)) ⟨a,z⟩ ⟨b,z'⟩)

def TwoLoops (i j k u : ℝ) : Prop :=
  0 < i ∧ i < j ∧ j < k ∧ k < u ∧
  nominal.G i = -1 ∧ nominal.G j = 1 ∧ nominal.G k = -1 ∧ nominal.G u = 1 ∧
  OnePair i j ∧ OnePair k u ∧
  (∀ δ, Winding nominal i j 1 δ ∧ Winding nominal k u (-1) δ) ∧
  (∀ q v w δ, 0 < q → zeroQ q v w δ →
    (scale q ∈ Icc i j ∧ (v : ℂ).re < 0) ∨ (scale q ∈ Icc k u ∧ 0 < (v : ℂ).re)) ∧
  ∀ p q v w δ, 0 < p → 0 < q → zeroQ p v w δ → zeroQ q v w δ → p = q

theorem twoLoops : ∃ i j k u, L ≤ i ∧ j ≤ M ∧ R ≤ k ∧ u ≤ S ∧ TwoLoops i j k u := by
  obtain ⟨i,j,hi,hij,hj,gi,gj,V,loc⟩ := firstWindow.trim
  obtain ⟨k,u,hk,hku,hu,gk,gu,W,loc'⟩ := secondWindow.trim
  obtain ⟨pl,lm,mr,_⟩ := placed
  have pi := pl.trans_le hi
  have jk := (lt_of_le_of_lt hj mr).trans_le hk
  have pk := (pl.trans lm).trans mr |>.trans_le hk
  refine ⟨i,j,k,u,hi,hj,hk,hu,pi,hij,jk,hku,gi,gj,gk,gu,physical V pi,physical W pk,
    fun δ => ⟨V.turns (Or.inl rfl) δ,W.turns (Or.inr rfl) δ⟩,?_,
    fun _ _ _ _ _ hp hq z z' => noRepeat hp hq z z'⟩
  intro q v w δ hq z
  rcases disjointBands (show 0 < scale q by unfold scale; positivity) z with
    ⟨hx,d⟩ | ⟨hx,d⟩
  · exact Or.inl ⟨loc _ hx _ _ z,d⟩
  · exact Or.inr ⟨loc' _ hx _ _ z,d⟩

end
end GHUX.Loop
