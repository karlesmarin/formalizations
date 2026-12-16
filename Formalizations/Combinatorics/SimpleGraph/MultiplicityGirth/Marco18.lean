/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Adyacencia18
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Carriles18
public import Batteries.Data.List.Lemmas

/-!
# Los caminos de la construcción quedan dentro de la relación certificada

Se realiza el esquema de adyacencias del Teorema 9 mediante la relación
en tres capas de Carriles18. Los índices naturales del modelo se comparan
paso por paso con las listas concretas que subdividen cada enlace.
Como consecuencia la unión definida a partir de los dieciocho órdenes
queda incluida en dicha relación si g≥3, para cualquier t.
El paso al certificado de cintura requiere además 4(6t+2)≥g.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Verificación de cada tipo de arista y de la numeración de todos los tramos.

## Main results

* `road_chain`: Cada lista de interiores da el camino indexado correcto.
* `network_frame`: Realización de las ocho condiciones del esquema de adyacencia.
* `net_covered`: Todas las aristas de la unión pertenecen a la relación en capas.
-/

@[expose] public section

namespace Multiplicidad.Montaje

open Multiplicidad.Corte Multiplicidad.Semilla Multiplicidad.Orden Point

def roadList (t g : Nat) (r : Road) := source t r :: (cable g r ++ [sink t r])

theorem road_size (t g : Nat) (r : Road) :
    (roadList t g r).length = slots g r + 2 := by simp [roadList,cable]

theorem road_index (t g : Nat) (r : Road) (j : Nat) (hj : j < (roadList t g r).length) :
    (roadList t g r)[j] = through t (slots g r + 1) r j := by
  cases j with
  | zero => rfl
  | succ j =>
    have len : (cable g r).length = slots g r := by simp [cable]
    rw [road_size] at hj
    have le : j ≤ slots g r := by omega
    change (cable g r ++ [sink t r])[j]'(by simp [len]; omega) = _
    by_cases small : j < slots g r
    · rw [through_inside _ _ (by omega) (by omega : j+1 < slots g r + 1),
          List.getElem_append_left (by omega)]
      simp [cable]
    · have eq : j = slots g r := by omega
      rw [List.getElem_append_right (by omega : (cable g r).length ≤ j)]
      simp [eq,len,through_end]

theorem road_chain {R : Point → Point → Prop} (t g : Nat) (r : Road)
    (step : ∀ j, j < slots g r + 1 →
      R (through t (slots g r + 1) r j) (through t (slots g r + 1) r (j+1))) :
    (roadList t g r).IsChain R := by
  apply List.isChain_iff_getElem.mpr
  intro j hj
  rw [road_index,road_index]
  rw [road_size] at hj
  exact step j (by omega)

theorem network_sym (t g : Nat) {x y : Point} (h : network t g x y) : network t g y x :=
  (roads t g false).sym (E := web t g)
    ((roads t (linkLen g) true).sym (E := armGraph t) ((arms t).sym (E := joins) joins_sym)) h

theorem network_arm (t g : Nat) (a : ArmID) (j : Nat) (hj : j < span t) :
    network t g (along t a j) (along t a (j+1)) :=
  Or.inl (Or.inl ((arms t).step joins (i := a) trivial hj))

theorem network_tail (t g : Nat) (k : Fin 3) (i : Bool) :
    network t g (old (oldZ k i)) (old (farPole i)) := by
  have h := network_arm t g (k,i) (2*(6*t+1)+2) (by unfold span; omega)
  rw [show 2*(6*t+1)+2+1 = span t by unfold span; omega, along_last, along_right] at h
  simpa [label] using h

theorem network_plain (t g : Nat) (e : Edge) (he : e ∈ plain) :
    network t g (old e.1) (old e.2) := by
  have tails : ∀ k i, network t g (old (tailEdge k i).1) (old (tailEdge k i).2) := by
    intro k i
    have h := network_sym t g (network_tail t g k i)
    have le : farPole i ≤ oldZ k i := by
      cases i <;> simp [farPole,oldZ] <;> omega
    simpa [tailEdge,edge,Nat.min_eq_right le,Nat.max_eq_left le] using h
  simp only [plain,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl,rfl⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  all_goals exact tails _ _

theorem network_long {g : Nat} (t : Nat) (hg : 3 ≤ g) (r : Road)
    (ok : (roads t g false).ok r) :
    (roadList t g r).IsChain (network t g) := by
  have same : slots g r + 1 = g := by
    cases r with
    | cross _ _ _ => exact False.elim (Bool.false_ne_true (Eq.symm ok.1))
    | base _ | cap _ _ => simp only [slots]; omega
  apply road_chain
  rw [same]
  exact fun _ hj => (roads t g false).step _ ok hj

theorem network_cross (t g : Nat) (k : Fin 3) (i : Bool) (j : Nat) (hj : j < 6*t) :
    (roadList t g (.cross k i j)).IsChain (network t g) := by
  apply road_chain
  intro m hm
  exact Or.inl ((roads t (linkLen g) true).step (armGraph t)
    (i := .cross k i j) (j := m) ⟨rfl,hj⟩ hm)

theorem network_frame (t : Nat) {g : Nat} (hg : 3 ≤ g) : Framework t g (network t g) := by
  refine ⟨network_sym t g,network_plain t g,?_,?_,?_,?_,?_,network_cross t g⟩
  · intro e he
    exact network_long t hg (.base e) ⟨rfl,he⟩
  · intro k i
    exact network_arm t g (k,i) 0 (by unfold span; omega)
  · intro k i j hj
    have h := network_arm t g (k,i) (2*j+1) (by unfold span; omega)
    rw [along_left t (k,i) hj, along_right] at h
    exact h
  · intro k i j hj
    have h := network_arm t g (k,i) (2*j+2) (by unfold span; omega)
    rw [show 2*j+2+1 = 2*(j+1)+1 by omega, along_right,
      along_left t (k,i) (show j+1 < 6*t+2 by omega)] at h
    exact h
  · intro k i
    exact network_long t hg (.cap k i) ⟨rfl,trivial⟩

theorem net_covered {t g : Nat} (hg : 3 ≤ g) {x y : Vert t g} (h : (net t g).Adj x y) :
    network t g x.val y.val := net_sub (network_frame t hg) h

end Multiplicidad.Montaje
