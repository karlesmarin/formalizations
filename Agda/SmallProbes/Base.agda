{-# OPTIONS --safe --without-K #-}

--| IDEA   one copy of the elementary vocabulary used by every file of the paper: paths,
--|        propositions, the small universe of propositions Omega, predicates on a universe,
--|        and the hypotheses (function extensionality, logical covers) as named types.
--| SCOPE  definitions and lemmas of plain MLTT; nothing here is assumed, every principle is a
--|        type that later files take as an explicit argument.
--| OPEN   none: this is the common vocabulary, not a result.
--|
--|
module Base where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

private
  variable
    i j : Level
    X Y : Set i

infixr 6 _×_
infixr 8 _∙_

--| Non-dependent pairs.
_×_ : Set i → Set j → Set (i ⊔ j)
A × B = Σ A (λ _ → B)

--| The empty type: the goal of every negative theorem.
data Empty : Set where

--| The unit type, at every level.
data One {u : Level} : Set u where
  star : One

--| Concatenation, inverse, congruence and transport of paths.
_∙_ : {x y z : X} → x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

rev : {x y : X} → x ≡ y → y ≡ x
rev refl = refl

ap : (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
ap f refl = refl

tr : (P : X → Set j) {x y : X} → x ≡ y → P x → P y
tr P refl v = v

--| Paths in a dependent pair: a path of first components and a transported second one.
pair-path : {B : X → Set j} {s t : Σ X B} (e : fst s ≡ fst t)
          → tr B e (snd s) ≡ snd t → s ≡ t
pair-path {s = x , a} {t = .x , .a} refl refl = refl

--| A proposition: any two elements are equal.
Prop₀ : Set i → Set i
Prop₀ A = (x y : A) → x ≡ y

--| A set: every path type is a proposition.
IsSet : Set i → Set i
IsSet A = (x y : A) → Prop₀ (x ≡ y)

cancel : {x y : X} (p : x ≡ y) → rev p ∙ p ≡ refl
cancel refl = refl

--| Hedberg's argument for a weakly constant operation on each path type.
hedberg : (h : (x y : X) → x ≡ y → x ≡ y)
        → ((x y : X) (p q : x ≡ y) → h x y p ≡ h x y q)
        → IsSet X
hedberg {X = A} h c x y p q =
  rev (fix p) ∙ ap (λ s → rev (h x x refl) ∙ s) (c x y p q) ∙ fix q
  where
  fix : {z : A} (r : x ≡ z) → rev (h x x refl) ∙ h x z r ≡ r
  fix refl = cancel (h x x refl)

--| Every proposition is a set.
prop-set : Prop₀ X → IsSet X
prop-set h = hedberg (λ x y _ → h x y) (λ x y p q → refl)

--| Paths in a subtype are paths of first components.
sub-path : {B : X → Set j} → ((x : X) → Prop₀ (B x))
         → {s t : Σ X B} → fst s ≡ fst t → s ≡ t
sub-path p {s} {t} e = pair-path e (p (fst t) _ _)

--| Propositions are closed under dependent pairs over a proposition (no extensionality).
sigma-prop : {B : X → Set j} → Prop₀ X → ((x : X) → Prop₀ (B x)) → Prop₀ (Σ X B)
sigma-prop p q s t = pair-path (p (fst s) (fst t)) (q (fst t) _ _)

--| A copy: maps both ways with both inverse laws.
record Copy (A : Set i) (B : Set j) : Set (i ⊔ j) where
  field
    enc : A → B
    dec : B → A
    read-write : (a : A) → dec (enc a) ≡ a
    write-read : (b : B) → enc (dec b) ≡ b

--| A has a copy in the universe at level u.
Small : (u : Level) → Set i → Set (lsuc u ⊔ i)
Small u A = Σ (Set u) (Copy A)

--| HYPOTHESIS TYPE: function extensionality for small dependent functions.
SmallFE : (u : Level) → Set (lsuc u)
SmallFE u = {A : Set u} {B : A → Set u} {f g : (a : A) → B a}
          → ((a : A) → f a ≡ g a) → f ≡ g

--| HYPOTHESIS TYPE: funext only for sections over subtypes of A.
SubFE : {u : Level} → Set u → Set (lsuc u)
SubFE {u} A = {B : A → Set u} → ((x : A) → Prop₀ (B x))
            → {C : Σ A B → Set u} {f g : (i : Σ A B) → C i}
            → ((i : Σ A B) → f i ≡ g i) → f ≡ g

all-to-sub : {u : Level} → SmallFE u → (A : Set u) → SubFE A
all-to-sub fe A p = fe

--| Propositions are closed under small dependent products (uses funext).
pi-prop : {u : Level} → SmallFE u → {A : Set u} {B : A → Set u}
        → ((x : A) → Prop₀ (B x)) → Prop₀ ((x : A) → B x)
pi-prop fe h f g = fe (λ x → h x (f x) (g x))

--| Being a proposition is a proposition (uses funext).
prop-prop : {u : Level} → SmallFE u → (A : Set u) → Prop₀ (Prop₀ A)
prop-prop fe A h k = fe (λ x → fe (λ y → prop-set h x y (h x y) (k x y)))

--| HYPOTHESIS TYPE: propositional extensionality (used only for the monoid laws).
PropExt : (u : Level) → Set (lsuc u)
PropExt u = {A B : Set u} → Prop₀ A → Prop₀ B → (A → B) → (B → A) → A ≡ B

--| The small propositions, and the predicates on the universe.
Ω : (u : Level) → Set (lsuc u)
Ω u = Σ (Set u) Prop₀

Pred : (u : Level) → Set (lsuc u)
Pred u = Set u → Ω u

--| HYPOTHESIS TYPE: funext for predicates (used only for the monoid laws).
PredFE : (u : Level) → Set (lsuc u)
PredFE u = {F G : Pred u} → ((X : Set u) → F X ≡ G X) → F ≡ G

--| Double negation: every goal is Empty, so a hypothesis under it is enough.
NotNot : Set i → Set i
NotNot X = (X → Empty) → Empty

--| F and G agree up to pointwise logical equivalence.
Agree : {u : Level} → Pred u → Pred u → Set (lsuc u)
Agree {u} F G = (X : Set u) → (fst (F X) → fst (G X)) × (fst (G X) → fst (F X))

--| Some code a decodes to F, up to logical equivalence.
Match : {u : Level} {A : Set u} → (A → Pred u) → Pred u → Set (lsuc u)
Match {A = A} d F = Σ A (λ a → Agree F (d a))

--| HYPOTHESIS TYPE: the decoder d is NOT-NOT surjective up to logical equivalence.
Dense : {u : Level} {A : Set u} → (A → Pred u) → Set (lsuc u)
Dense {u} d = (F : Pred u) → NotNot (Match d F)
