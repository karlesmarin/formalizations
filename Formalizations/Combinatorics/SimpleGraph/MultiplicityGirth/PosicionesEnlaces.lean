/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ArcosUnicos

/-!
# Posición de los extremos y exceso de longitud de cada enlace

Cuando la diferencia simétrica es un ciclo se sitúan en él los dos extremos de cada enlace positivo, sin repeticiones. La cintura g impone una longitud de al menos g−r y acota la distancia del extremo opuesto a la antípoda por el exceso, si r<g. Se contabiliza el total de longitudes y el número de enlaces.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interviene la biyección explícita del ciclo de aristas variables con su soporte.

## Main results

* `Circle.num_links`: Número de enlaces sin vértices de grado cuatro
* `Circle.place_inj`: Extremos de enlace distintos
* `Circle.near_anti`: El exceso cubre la distancia a la antípoda
* `Circle.total_len`: Cota de orden con excesos
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos
open scoped ENat Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V} {p g : Nat}
variable {D : Duo G p} (C : Circle D) (T : Links D I)

def Circle.place (i : I) (b : Bool) : Nat :=
  ((Equiv.ofBijective C.enumerate C.bijection).symm
    ⟨(T.R i).tip b,(T.R i).marked b⟩).val

theorem Circle.place_lt (i : I) (b : Bool) : C.place T i b < 2*D.r :=
  ((Equiv.ofBijective C.enumerate C.bijection).symm
    ⟨(T.R i).tip b,(T.R i).marked b⟩).isLt

theorem Circle.site (i : I) (b : Bool) : C.atPos (C.place T i b) = (T.R i).tip b := by
  let e := Equiv.ofBijective C.enumerate C.bijection
  exact congrArg Subtype.val (e.apply_symm_apply ⟨(T.R i).tip b,(T.R i).marked b⟩)

theorem Circle.place_inj : Function.Injective (fun a : I × Bool => C.place T a.1 a.2) := by
  intro a b h
  apply T.port_inj
  change (T.R a.1).tip a.2 = (T.R b.1).tip b.2
  rw [← C.site T,← C.site T]
  exact congrArg C.atPos h

include C T in
theorem Circle.num_links : Fintype.card I + p = D.r := by
  have a := T.count
  rw [C.support_size] at a
  omega

def Links.slack (g : Nat) (i : I) : Nat := (T.R i).body.card - (g-D.r)

theorem Circle.one_around (gir : (g : ℕ∞) ≤ G.egirth) (i : I) (b : Bool) :
    g ≤ (T.R i).body.card + gap D.r (C.place T i b) (C.place T i (!b)) := by
  have d := C.around (C.place_lt T i b) (C.place_lt T i (!b))
  rw [C.site T,C.site T] at d
  have := (T.R i).one b D.sub gir d
  omega

include C in
theorem Circle.full_len (gir : (g : ℕ∞) ≤ G.egirth) (i : I) :
    (T.R i).body.card = (g-D.r)+T.slack g i := by
  have a := C.one_around T gir i true
  have b := gap_bound (C.place_lt T i true) (C.place_lt T i (!true))
  unfold Links.slack
  omega

theorem Circle.near_anti (gir : (g : ℕ∞) ≤ G.egirth) (lo : D.r < g) (i : I) (b : Bool) :
    gap D.r (antipode D.r (C.place T i b)) (C.place T i (!b)) ≤ T.slack g i := by
  have h := C.one_around T gir i b
  have a := opposite_gap (C.place_lt T i b) (C.place_lt T i (!b))
  rw [C.full_len T gir] at h
  omega

include C in
theorem Circle.total_len (gir : (g : ℕ∞) ≤ G.egirth) :
    D.r+p+(D.r-p)*(g-D.r)+(∑ i, T.slack g i) ≤ Nat.card V := by
  have h := T.length
  simp_rw [C.full_len T gir] at h
  have a := C.num_links T
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,
    show Fintype.card I = D.r-p by omega,← Nat.add_assoc] at h
  exact h

end

end Multiplicidad.Pareja
