{-# OPTIONS --safe --without-K #-}

--| IDEA   the meet of predicates (pointwise conjunction) makes U -> Omega a commutative idempotent
--|        monoid in U+; by Probes.no-logical-copy no magma in U is isomorphic to it.
--| SCOPE  the non-copy statement (no-small-magma) needs small funext only. The monoid laws, as
--|        equalities, need propositional extensionality and funext for predicates (module Laws).
--| OPEN   the same for groups without univalence.
--| The non-copy statement is a corollary of Probes.no-logical-copy (paper, Corollary 3).
module MoreStructures where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Probes using (no-logical-copy)

--| Pointwise conjunction, and the always-true predicate.
meet : {u : Level} → Pred u → Pred u → Pred u
meet F G T = (fst (F T) × fst (G T)) , sigma-prop (snd (F T)) (λ _ → snd (G T))

top : {u : Level} → Pred u
top _ = One , (λ { star star → refl })

--| COROLLARY: no operation on a small type is isomorphic to the meet (small funext only).
--| A fortiori no small monoid or semilattice is.
no-small-magma : {u : Level} → SmallFE u
               → (M : Set u) (_∙M_ : M → M → M) (c : Copy (Pred u) M)
               → ((F G : Pred u) → Copy.enc c (meet F G) ≡ Copy.enc c F ∙M Copy.enc c G)
               → Empty
no-small-magma fe M _∙M_ c _ = no-logical-copy fe M (Copy.dec c) (Copy.enc c)
  (λ F X → tr (λ G → fst (G X)) (Copy.read-write c F)
         , tr (λ G → fst (G X)) (rev (Copy.read-write c F)))

--| The monoid laws, as equalities of predicates.
module Laws {u : Level} (fe : SmallFE u) (pfe : PredFE u) (pe : PropExt u) where

  --| Two equivalent propositions are equal (the only use of propext).
  Ω-path : (P Q : Ω u) → (fst P → fst Q) → (fst Q → fst P) → P ≡ Q
  Ω-path P Q f g = sub-path (prop-prop fe) (pe (snd P) (snd Q) f g)

  ext : (F G : Pred u) → ((T : Set u) → fst (F T) → fst (G T))
      → ((T : Set u) → fst (G T) → fst (F T)) → F ≡ G
  ext F G f g = pfe (λ T → Ω-path (F T) (G T) (f T) (g T))

  --| Monoid laws: unit, commutative, idempotent, associative.
  unit-law : (F : Pred u) → meet top F ≡ F
  unit-law F = ext (meet top F) F (λ _ p → snd p) (λ _ x → star , x)

  comm : (F G : Pred u) → meet F G ≡ meet G F
  comm F G = ext (meet F G) (meet G F) (λ _ p → snd p , fst p) (λ _ p → snd p , fst p)

  idem : (F : Pred u) → meet F F ≡ F
  idem F = ext (meet F F) F (λ _ p → fst p) (λ _ x → x , x)

  assoc : (F G H : Pred u) → meet (meet F G) H ≡ meet F (meet G H)
  assoc F G H = ext (meet (meet F G) H) (meet F (meet G H))
    (λ _ p → fst (fst p) , (snd (fst p) , snd p))
    (λ _ p → (fst p , fst (snd p)) , snd (snd p))
