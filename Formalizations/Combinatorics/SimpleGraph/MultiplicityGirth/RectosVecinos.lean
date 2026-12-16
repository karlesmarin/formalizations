/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AlternarCirculo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParMonocromo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EnlacesRectos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RamasMoore

/-!
# Exclusión de enlaces rectos en posiciones consecutivas

Si r es par y supera dos, dos aristas variables antípodas tienen el mismo color. La existencia de sendos enlaces rectos entre sus extremos produciría una traza cerrada no vacía soportada en esas dos aristas y aristas comunes. El argumento de paridad impide este subconjunto propio en una fila hamiltoniana.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La suma de trazas se realiza por diferencia simétrica. La arista variable seleccionada permanece y certifica que la suma no es vacía.

## Main results

* `Links.parallel`: Dos trazas paralelas incompatibles con aristas variables del mismo color
* `Circle.no_successor`: No hay posiciones rectas sucesivas en el caso par
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Paridad
open scoped symmDiff Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V} {p : Nat}
variable {D : Duo G p} (C : Circle D) (T : Links D I)

theorem Links.parallel {i j : I} {b c : Bool} {e f : Sym2 V}
    (big : 2 < D.r) (he : e ∈ D.delta) (hf : f ∈ D.delta) (ne : e ≠ f)
    (same : f ∈ D.left ↔ e ∈ D.left)
    (first : Trace G ((T.R i).tip b) ((T.R j).tip c) {e})
    (last : Trace G ((T.R i).tip (!b)) ((T.R j).tip (!c)) {f}) :
    False := by
  let U := (({e} ∆ (T.R j).body) ∆ {f}) ∆ (T.R i).body
  have tr : Trace G ((T.R i).tip b) ((T.R i).tip b) U :=
    ((first.join ((T.R j).trace c)).join last.symm).join ((T.R i).trace b).symm
  apply D.forbid (U := U) big he hf same
  · intro x hx
    have a := T.common i
    have b := T.common j
    simp only [U,Finset.mem_symmDiff,Finset.mem_singleton] at hx
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    have sa : x ∈ (T.R i).body → x ∈ D.left ∩ D.right := fun h => a h
    have sb : x ∈ (T.R j).body → x ∈ D.left ∩ D.right := fun h => b h
    tauto
  · intro x
    rw [tr.2,ZModModule.add_self]
  · have miss (k : I) : e ∉ (T.R k).body := by
      intro hk
      have m := Finset.mem_inter.mp (T.common k hk)
      rcases Finset.mem_symmDiff.mp he with h|h
      · exact h.2 m.2
      · exact h.2 m.1
    exact ⟨e,by simp [U,Finset.mem_symmDiff,miss,ne]⟩

omit [Fintype V] in
theorem Circle.trace_edge {x : Nat} (hx : x < 2*D.r) :
    Trace G (C.atPos x) (C.atPos (succAt D.r x)) {C.edge x} :=
  Moore.edge_trace (D.sub (C.next hx))

theorem Circle.no_successor (big : 2 < D.r) (even : D.r%2 = 0)
    {x : Nat} (hx : x ∈ C.slots T) : succAt D.r x ∉ C.slots T := by
  intro hy
  obtain ⟨i,b,si,rfl⟩ := (C.slot_iff T).mp hx
  obtain ⟨j,c,sj,adj⟩ := (C.slot_iff T).mp hy
  have ht := C.place_lt T i b
  let e := C.edge (C.place T i b)
  let f := C.edge (antipode D.r (C.place T i b))
  have distinct : e ≠ f := by
    intro eq
    have a := C.distinct ht (anti_bound ht) eq
    unfold antipode at a
    split at a <;> omega
  have t : Trace G (C.atPos (C.place T i b))
      (C.atPos (succAt D.r (C.place T i b))) {e} := C.trace_edge ht
  have u : Trace G (C.atPos (antipode D.r (C.place T i b)))
      (C.atPos (succAt D.r (antipode D.r (C.place T i b)))) {f} := C.trace_edge (anti_bound ht)
  rw [← adj,C.site T,C.site T] at t
  rw [← anti_succ ht,← adj,(C.straight_iff T i b).mp si,(C.straight_iff T j c).mp sj,
    C.site T,C.site T] at u
  exact T.parallel big (C.variable ht) (C.variable (anti_bound ht)) distinct
    (C.opposite_color ht even) t u

end

end Multiplicidad.Pareja
