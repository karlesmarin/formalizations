/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ParidadContraccion

/-!
# Biyectividad del código al subdividir una arista

Se divide una arista en dos aristas consecutivas que se encuentran en un vértice nuevo. La ecuación de paridad en ese vértice fuerza que ambas lleven el mismo bit. Copiar el bit y volver a olvidar la última coordenada define una biyección entre los códigos de incidencia de los multigrafos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La operación admite que la arista inicial sea un lazo, en cuyo caso las nuevas aristas son paralelas.

## Main results

* `copy_test`: La evaluación binaria no cambia cuando se duplica el bit
* `equal_bits`: Las dos aristas nuevas llevan necesariamente el mismo bit
* `splitEquiv`: Equivalencia de los códigos antes y después de subdividir
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open scoped Classical
noncomputable section

variable {V E R : Type}

def splitEdge (G : Multi V E) (e : E) : Multi (Option V) (Option E) where
  src
    | none => none
    | some a => some (G.src a)
  dst
    | none => some (G.dst e)
    | some a => if a = e then none else some (G.dst a)

def copy (e : E) (x : E → R) : Option E → R
  | none => x e
  | some a => x a

def forget (z : Option E → R) (a : E) := z (some a)

theorem copy_forget {z : Option E → R} {e : E} (eq : z none = z (some e)) :
    copy e (forget z) = z := by
  funext a
  cases a with
  | none => exact eq.symm
  | some => rfl

variable [Fintype E] {G : Multi V E} {e : E}

theorem split_test (G : Multi V E) (e : E) (z : Option E → ZMod 2) (f : Option V → ZMod 2) :
    test (splitEdge G e) z f =
      z none * (f none + f (some (G.dst e))) +
      (z (some e) * (f (some (G.src e)) + f none) +
        ∑ a : Rest e, z (some a.val) * col G (forget f) a.val) := by
  rw [test,Fintype.sum_option,Fintype.sum_eq_add_sum_subtype_ne _ e]
  simp [col,splitEdge,forget,Rest]
  apply Finset.sum_congr rfl
  intro a _
  rw [ite_eq_right a.property]

theorem copy_test (G : Multi V E) (e : E) (x : E → ZMod 2) (f : Option V → ZMod 2) :
    test (splitEdge G e) (copy e x) f = test G x (forget f) := by
  rw [split_test,test,Fintype.sum_eq_add_sum_subtype_ne _ e]
  have cancel (a b c : ZMod 2) : a+b+(c+a) = c+b := by
    rw [add_comm c a,add_add_add_comm,ZModModule.add_self,zero_add,add_comm]
  simp only [copy]
  rw [← add_assoc,← mul_add,cancel]
  rfl

theorem equal_bits {z : Option E → ZMod 2} (hz : Valid (splitEdge G e) z) :
    z none = z (some e) := by
  let f : Option V → ZMod 2 := fun a => Option.elim a 1 (fun _ => 0)
  have eq := hz f
  rw [split_test] at eq
  simp [col,forget,f] at eq
  exact (eq_neg_of_add_eq_zero_left eq).trans (ZModModule.neg_eq_self _)

theorem forget_valid {z : Option E → ZMod 2} (hz : Valid (splitEdge G e) z) :
    Valid G (forget z) := by
  intro f
  let g : Option V → ZMod 2 := fun a => Option.elim a 0 f
  have eq := hz g
  rw [← copy_forget (equal_bits hz),copy_test] at eq
  exact eq

theorem copy_valid (e : E) {x : E → ZMod 2} (hx : Valid G x) :
    Valid (splitEdge G e) (copy e x) := by
  intro f
  rw [copy_test]
  exact hx _

def splitEquiv (G : Multi V E) (e : E) : Words G ≃ Words (splitEdge G e) where
  toFun := fun x => ⟨copy e x.val,copy_valid e x.property⟩
  invFun := fun z => ⟨forget z.val,forget_valid z.property⟩
  left_inv := fun _ => rfl
  right_inv := fun z => Subtype.ext (copy_forget (equal_bits z.property))

theorem split_count (G : Multi V E) (e : E) :
    Nat.card (Words (splitEdge G e)) = Nat.card (Words G) :=
  (Nat.card_congr (splitEquiv G e)).symm

end

end Multiplicidad.Subdivision
