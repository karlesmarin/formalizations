{-# OPTIONS --safe --without-K #-}

--| IDEA   one weakly initial family of covers of A x A (local WISC) gives, NOT-NOT, labels for every
--|        matrix: a label records a span of the family and the fiber to inspect. Then
--|        Coverage.obstruction rules out a mere logical enumeration.
--| SCOPE  small dependent funext, a small truncation (Squashing u) and one level up, local WISC at
--|        A x A under NOT-NOT. No propext, choice of representatives, quotient or set truncation;
--|        A need not be a set.
--| OPEN   whether local WISC at A x A can be avoided.
--| Built on Coverage.agda. no-mere asks SmallFE (Probes.agda uses small funext).
--|
module LocalWISC where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base
open import Coverage

module Local {u : Level} (s : Squashing u) (A : Set u) (d : A → Pred u) where
  open Squashing s

  X : Set u
  X = A × A

  E : A → Ω u
  E a = d a One

  --| f covers X: every point merely has a preimage.
  Cover : {Y : Set u} → (Y → X) → Set u
  Cover {Y} f = (x : X) → sq (Σ Y (λ y → f y ≡ x))

  --| Local WISC: every cover of X is refined, NOT-NOT, by one from a small family.
  record LocalWISC : Set (lsuc u) where
    field
      J : Set u
      I : J → Set u
      refine : {Y : Set u} (f : Y → X) → Cover f
             → NotNot (Σ J (λ j → Σ (I j → Y) (λ g → Cover (λ i → f (g i)))))

  --| a is a correct code for the entry M x.
  Good : (X → Ω u) → X → A → Set u
  Good M x a = (fst (M x) → fst (E a)) × (fst (E a) → fst (M x))

  Total : (X → Ω u) → Set u
  Total M = (x : X) → sq (Σ A (Good M x))

  --| What is actually used: a small family of spans, one of which codes each total matrix.
  record Family : Set (lsuc u) where
    field
      K : Set u
      I : K → Set u
      left : (k : K) → I k → X
      right : (k : K) → I k → A
      enough : (M : X → Ω u) → Total M →
               NotNot (Σ K (λ k → Cover (left k) ×
                 ((i : I k) → Good M (left k i) (right k i))))

  --| Local WISC gives such a family.
  spans : LocalWISC → Family
  spans w = record
    { K = K
    ; I = λ k → I (fst k)
    ; left = λ k → fst (snd k)
    ; right = λ k → snd (snd k)
    ; enough = enough }
    where
    open LocalWISC w
    K : Set u
    K = Σ J (λ j → (I j → X) × (I j → A))
    l : (k : K) → I (fst k) → X
    l k = fst (snd k)
    r : (k : K) → I (fst k) → A
    r k = snd (snd k)

    enough : (M : X → Ω u) → Total M →
             NotNot (Σ K (λ k → Cover (l k) ×
               ((i : I (fst k)) → Good M (l k i) (r k i))))
    enough M tot reject = refine f onto
      (λ { (j , g , hit) → reject ((j , (λ i → f (g i)) ,
           (λ i → fst (snd (g i)))) , hit , (λ i → snd (snd (g i)))) })
      where
      Y : Set u
      Y = Σ X (λ x → Σ A (Good M x))
      f : Y → X
      f = fst
      onto : Cover f
      onto x = out (prop _) (λ v → point ((x , v) , refl)) (tot x)

  module With (w : Family) where
    open Family w

    --| The alphabet is fixed BEFORE the matrix: a span and a point of X.
    B : Set u
    B = K × X

    Fiber : K → X → Set u
    Fiber k x = Σ (I k) (λ i → (left k i ≡ x) × fst (E (right k i)))

    D : B → Ω u
    D (k , x) = sq (Fiber k x) , prop _

    --| Every matrix is NOT-NOT realized in B.
    matrices : ((M : X → Ω u) → Total M) → Matrices A D
    matrices all N reject = enough M (all M)
      (λ { (k , hit , ok) → reject ((λ p q → k , p , q) ,
        (λ p q → up k hit ok (p , q) , down k ok (p , q))) })
      where
      M : X → Ω u
      M x = N (fst x) (snd x)

      P : X → Set u
      P x = fst (M x)

      OK : K → Set u
      OK k = (i : I k) → Good M (left k i) (right k i)

      up : (k : K) → Cover (left k) → OK k → (x : X) → P x → sq (Fiber k x)
      up k hit ok x v = out (prop _)
        (λ { (i , e) → point (i , e , fst (ok i) (tr P (rev e) v)) }) (hit x)

      down : (k : K) → OK k → (x : X) → sq (Fiber k x) → P x
      down k ok x = out (snd (M x))
        (λ { (i , e , v) → tr P e (snd (ok i) v) })

    no-mere : SmallFE u → (t : Squashing (lsuc u)) → Mere t d → Empty
    no-mere fe t h = obstruction fe A d B D
       (mere-to-dense t {d = d} h) (matrices all)
      where
      all : (M : X → Ω u) → Total M
      all M x = lower (Squashing.out t (lifted (prop _))
        (λ z → lift (point (fst z , snd z One))) (h (λ _ → M x)))

  --| THEOREM: with local WISC at A x A (NOT-NOT), a mere cover is impossible.
  by-wisc : SmallFE u → (t : Squashing (lsuc u)) → NotNot LocalWISC → Mere t d → Empty
  by-wisc fe t nn h = nn (λ w → With.no-mere (spans w) fe t h)
