{-# OPTIONS --safe --without-K #-}

--| IDEA   the probe diagonal of Probes.agda, restated as follows: a NOT-NOT surjective decoder
--|        is impossible as soon as every A x A matrix of small propositions can (NOT-NOT) be realized by
--|        labels in some small B. The files of §5 (EffectiveNames, LocalWISC) only supply such labels.
--| SCOPE  W-types and small dependent funext, as in Probes.agda; Squashing (a small truncation
--|        interface) and Mere (a truncated cover) are named types, used only by the §5 files.
--| OPEN   whether a merely surjective decoder is impossible with no further hypothesis.
--| The obstruction below comes from Probes.Proof.Diagonal.
--|
module Coverage where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Probes using (module Proof)

--| A weak interface for propositional truncation at one level (no computation rule).
record Squashing (u : Level) : Set (lsuc u) where
  field
    sq : Set u → Set u
    prop : (T : Set u) → Prop₀ (sq T)
    point : {T : Set u} → T → sq T
    out : {T P : Set u} → Prop₀ P → (T → P) → sq T → P

--| Labels in B for an A x A matrix M of small propositions, chosen simultaneously.
Realize : {u : Level} {A B : Set u} → (B → Ω u) → (A → A → Ω u) → Set u
Realize {A = A} {B} E M = Σ (A → A → B) λ c → (p q : A) →
  (fst (M p q) → fst (E (c p q))) × (fst (E (c p q)) → fst (M p q))

--| Every matrix can, NOT-NOT, be realized in B.
Matrices : {u : Level} (A : Set u) {B : Set u} → (B → Ω u) → Set (lsuc u)
Matrices {u} A E = (M : A → A → Ω u) → NotNot (Realize E M)

--| Chosen codes in B for the truth of every small proposition.
record TruthCodes {u : Level} {B : Set u} (E : B → Ω u) : Set (lsuc u) where
  field
    c : Ω u → B
    up : (P : Ω u) → fst P → fst (E (c P))
    down : (P : Ω u) → fst (E (c P)) → fst P

--| Truth codes realize every matrix, entry by entry.
codes-to-matrices : {u : Level} {A B : Set u} {E : B → Ω u}
                  → TruthCodes E → Matrices A E
codes-to-matrices v M k = k ((λ p q → c (M p q)) ,
  (λ p q → up (M p q) , down (M p q)))
  where open TruthCodes v

--| THEOREM (obstruction, probe form): a NOT-NOT surjective decoder rules out realizing every
--| matrix in any small alphabet B. Only the one matrix Proof.M is used.
obstruction : {u : Level} → SmallFE u → (A : Set u) (d : A → Pred u) (B : Set u) (E : B → Ω u)
            → Dense d → Matrices A E → Empty
obstruction fe A d B E dense mat =
  mat (λ p q → M p q , M-prop p q)
    (λ { (c , law) → Diagonal.contradiction (dense-cover dense) c
           (λ p q → snd (law p q) , fst (law p q)) })
  where open Proof fe A d B E

--| A cover that exists merely, in a truncation one level up.
Mere : {u : Level} → Squashing (lsuc u) → {A : Set u} → (A → Pred u) → Set (lsuc u)
Mere {u} t d = (F : Pred u) → Squashing.sq t (Match d F)

--| A mere cover is NOT-NOT a cover, because the goal is empty.
mere-to-dense : {u : Level} (t : Squashing (lsuc u)) {A : Set u} {d : A → Pred u}
              → Mere t d → Dense d
mere-to-dense {u} t h F k = lower (Squashing.out t {P = Void} (λ ()) (λ a → raise (k a)) (h F))
  where
  data Void : Set (lsuc u) where
  raise : Empty → Void
  raise ()
  lower : Void → Empty
  lower ()

--| Lifting a small type one level up (to eliminate the upper truncation into it).
data Lift {u : Level} (T : Set u) : Set (lsuc u) where
  lift : T → Lift T

lower : {u : Level} {T : Set u} → Lift T → T
lower (lift x) = x

lifted : {u : Level} {T : Set u} → Prop₀ T → Prop₀ (Lift T)
lifted p (lift x) (lift y) = ap lift (p x y)

--| Under a mere cover, the constant predicates give a small truncation (Church encoding over A).
--| No simultaneous choice is made.
module Church {u : Level} (fe : SmallFE u) (A : Set u) (d : A → Pred u) where

  El : A → Set u
  El a = fst (d a One)

  S : Set u → Set u
  S T = (a : A) → (T → El a) → El a

  from-mere : (t : Squashing (lsuc u)) → Mere t d → Squashing u
  from-mere t h = record
    { sq = S
    ; prop = λ T → pi-prop fe (λ a → pi-prop fe (λ _ → snd (d a One)))
    ; point = λ x a k → k x
    ; out = go }
    where
    go : {T P : Set u} → Prop₀ P → (T → P) → S T → P
    go {P = P} w k c = lower (Squashing.out t (lifted w)
      (λ { (a , l) → lift (snd (l One) (c a (λ x → fst (l One) (k x)))) })
      (h (λ _ → P , w)))
