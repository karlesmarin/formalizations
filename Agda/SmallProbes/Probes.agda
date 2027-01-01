{-# OPTIONS --safe --without-K #-}

--| IDEA   quantify over a small W-type of probes instead of over all small types, and replace
--|        truncation by a small substitute that eliminates only into accessibility of labelled relations.
--| SCOPE  W-types and small dependent funext. No propext, no resizing, no truncation, no
--|        small quantifier. Every profile is NOT-NOT named by A on the probes (this follows
--|        from a decoder A -> (U -> Omega) NOT-NOT surjective up to logical equivalence), and chosen labels in an arbitrary small B for one matrix of small propositions.
--| OPEN   can the codes of that matrix be removed (merely surjective decoder)?
--|
--|
--|
--| Layout (31-dec, unification). Module Trees holds the tree machinery and ONE diagonal
--| argument (Trees.Argument), parametric in the notion of naming. Proof instantiates it with
--| probes; Surjective.agda and EdgeResizing.agda instantiate it with all small types.
module Probes where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Base

--| THE TREES. Everything here depends only on the index type A.
module Trees {u : Level} (A : Set u) where

  --| Trees over X: leaves, forks indexed by X, and gates whose arity is a path a = b in A.
  --| The gates select a summand without any proof irrelevance of paths in A.
  data V (X : Set u) : Set u where
    leaf : V X
    fork : (X → V X) → V X
    gate : (a b : A) → (a ≡ b → V X) → V X

  data Zero : Set u where

  data _⊎_ (X Y : Set u) : Set u where
    inl : X → X ⊎ Y
    inr : Y → X ⊎ Y

  infix 5 _◁_ _⊴_
  --| Strict descent: s lies strictly below t, through one or more children.
  _◁_ : {X : Set u} → V X → V X → Set u
  s ◁ leaf = Zero
  _◁_ {X} s (fork f) = Σ X (λ x → (s ≡ f x) ⊎ (s ◁ f x))
  s ◁ gate a b f = Σ (a ≡ b) (λ p → (s ≡ f p) ⊎ (s ◁ f p))

  _⊴_ : {X : Set u} → V X → V X → Set u
  s ⊴ t = (s ≡ t) ⊎ (s ◁ t)

  --| Descent is transitive (recursion on the upper tree).
  trans : {X : Set u} {r s : V X} (t : V X) → r ◁ s → s ◁ t → r ◁ t
  trans leaf h ()
  trans (fork f) h (x , inl refl) = x , inr h
  trans (fork f) h (x , inr k) = x , inr (trans (f x) h k)
  trans (gate a b f) h (p , inl refl) = p , inr h
  trans (gate a b f) h (p , inr k) = p , inr (trans (f p) h k)

  data Side : Set u where
    left right : Side

  choose : Set u → Side → Set u
  choose X left = X
  choose X right = V X

  --| X together with its trees: X + V X.
  grow : Set u → Set u
  grow X = Σ Side (choose X)

  --| A join of I into Y: a strict upper bound in V Y for every I-family of trees.
  record Join (I Y : Set u) : Set u where
    constructor join
    field
      bound : (I → V Y) → V Y
      below : (f : I → V Y) (i : I) → f i ◁ bound f
  open Join public

  --| A join of X into Y carries trees over X to trees over Y.
  lift : {X Y : Set u} → Join X Y → V X → V Y
  lift e leaf = leaf
  lift e (fork f) = bound e (λ x → lift e (f x))
  lift e (gate a b f) = gate a b (λ p → lift e (f p))

  Pres : {X Y : Set u} → (V X → V Y) → Set u
  Pres f = ∀ {w t} → w ◁ t → f w ◁ f t

  --| The lifted map preserves strict descent.
  lift-pres : {X Y : Set u} (e : Join X Y) → Pres (lift e)
  lift-pres e {t = leaf} ()
  lift-pres e {t = fork f} (x , inl refl) = below e (λ a → lift e (f a)) x
  lift-pres e {t = fork f} (x , inr k) =
    trans (lift e (fork f)) (lift-pres e {t = f x} k) (below e (λ a → lift e (f a)) x)
  lift-pres e {t = gate a b f} (p , inl refl) = p , inl refl
  lift-pres e {t = gate a b f} (p , inr k) = p , inr (lift-pres e {t = f p} k)

  --| Y is bigger than X: both X and its trees join into Y.
  D : Set u → Set u → Set u
  D X Y = Join X Y × Join (V X) Y

  --| Well-founded induction on descent, with a motive at any level.
  module Desc {k : Level} {Z : Set u} (P : V Z → Set k)
              (step : (t : V Z) → ((s : V Z) → s ◁ t → P s) → P t) where

    extend : (t : V Z) → ((s : V Z) → s ◁ t → P s)
           → (s : V Z) → s ⊴ t → P s
    extend t h .t (inl refl) = step t h
    extend t h s (inr k) = h s k

    go : (t s : V Z) → s ◁ t → P s
    go leaf s ()
    go (fork f) s (x , k) = extend (f x) (go (f x)) s k
    go (gate a b f) s (p , k) = extend (f p) (go (f p)) s k

    ind : (t : V Z) → P t
    ind t = step t (go t)

  select : {X Y : Set u} (a : Side) → (choose X a → V Y) → grow X → V Y
  select left f (left , x) = f x
  select left f (right , x) = leaf
  select right f (left , x) = leaf
  select right f (right , x) = f x

  here : {X Y : Set u} (a : Side) (f : choose X a → V Y) (x : choose X a)
       → f x ≡ select {X} a f (a , x)
  here left f x = refl
  here right f x = refl

  --| D X (grow X): extend a family by leaves on the other summand and fork.
  side-join : (X : Set u) (a : Side) → Join (choose X a) (grow X)
  side-join X a = join (λ f → fork (select {X} a f))
    (λ f x → (a , x) , inl (here {X} a f x))

  --| A summand of a sum over A tagged by a proposition joins into the whole sum.
  module Tags {C : A → Set u} (h : (p : A) → Prop₀ (C p))
              (B : (p : A) → C p → Set u) (p : A) (r : C p) where
    Whole : Set u
    Whole = Σ A (λ b → Σ (C b) (λ w → grow (B b w)))

    get : (b : A) (w : C b) → grow (B b w) → b ≡ p → grow (B p r)
    get .p w x refl = tr (λ z → grow (B p z)) (h p w r) x

    law : (x : grow (B p r)) → get p r x refl ≡ x
    law x = ap (λ e → tr (λ z → grow (B p z)) e x) (prop-set (h p) r r (h p r r) refl)

    branch : (a : Side) (f : choose (B p r) a → V Whole) → Whole → V Whole
    branch a f (b , w , x) = gate b p (λ e → select {B p r} a f (get b w x e))

    one : (a : Side) → Join (choose (B p r) a) Whole
    one a = join (λ f → fork (branch a f))
      (λ f x → (p , r , a , x) , inr (refl ,
        inl (here {B p r} a f x ∙ ap (select {B p r} a f) (rev (law (a , x))))))

  --| D (B p r) (Σ b. Σ (w : C b). grow (B b w)), for C proposition-valued.
  tagged : {C : A → Set u} → ((p : A) → Prop₀ (C p))
         → (B : (p : A) → C p → Set u) (p : A) (r : C p)
         → D (B p r) (Σ A (λ b → Σ (C b) (λ w → grow (B b w))))
  tagged h B p r = Tags.one h B p r left , Tags.one h B p r right

  --| Accessibility of a small proposition-valued relation R, as a W-type with a fit predicate.
  --| Funext is needed only for sections over subtypes of A (SubFE).
  module Access (fe : SubFE A) (R : A → A → Set u) (R-prop : (p q : A) → Prop₀ (R p q)) where

    Preds : A → Set u
    Preds q = Σ A (λ p → R p q)

    data Raw : Set u where
      roll : (p : A) → (Preds p → Raw) → Raw

    Fits : A → Raw → Set u
    Fits q (roll p k) = (p ≡ q) × ((z : Preds p) → Fits (fst z) (k z))

    --| q is accessible: a raw tree that fits q.
    Acc : A → Set u
    Acc q = Σ Raw (Fits q)

    acc : {q : A} → ((z : Preds q) → Acc (fst z)) → Acc q
    acc {q} h = roll q (λ z → fst (h z)) , refl , (λ z → snd (h z))

    agree : (s t : Raw) (q : A) (a : Fits q s) (b : Fits q t)
          → _≡_ {A = Acc q} (s , a) (t , b)
    agree (roll p k) (roll .p l) .p (refl , h) (refl , g) =
      ap (acc {q = p}) (fe {B = λ x → R x p} (λ x → R-prop x p)
        {f = λ z → k z , h z} {g = λ z → l z , g z}
        (λ z → agree (k z) (l z) (fst z) (h z) (g z)))

    --| Accessibility is a proposition: so mere witnesses can be used to prove it.
    acc-prop : (q : A) → Prop₀ (Acc q)
    acc-prop q a b = agree (fst a) (fst b) q (snd a) (snd b)

    --| The rank of an accessibility tree as a type, built directly (used when every small type
    --| is a candidate: Surjective.agda, EdgeResizing.agda). The probe instance reads it as a probe.
    rank : Raw → Set u
    rank (roll q k) = Σ A (λ p → Σ (R p q) (λ r → grow (rank (k (p , r)))))

    --| The rank of a child joins into the rank of its parent.
    rank-lower : (q : A) (k : Preds q → Raw)
               → (p : A) (r : R p q) → D (rank (k (p , r))) (rank (roll q k))
    rank-lower q k p r = tagged (λ b → R-prop b q) (λ b w → rank (k (b , w))) p r

  --| THE DIAGONAL, written once. Its inputs:
  --|   Names a Y   "the code a names the type Y" (any relation, small or large);
  --|   Cand, H     the types the recursion may look at (all small types, or the probes);
  --|   cover       every type is NOT-NOT named;
  --|   edge, cases a named type joining into a named type gives an edge of R, and back;
  --|   read, lower each accessibility tree is read as a candidate one step above its children.
  --| Output: Empty.
  module Argument {k l : Level} (fe : SubFE A)
    (R : A → A → Set u) (R-prop : (p q : A) → Prop₀ (R p q))
    (Names : A → Set u → Set k)
    (Cand : Set l) (H : Cand → Set u)
    (cover : (Y : Set u) → NotNot (Σ A (λ a → Names a Y)))
    (edge : {Y : Set u} (p q : A) (c : Cand) → Names p (H c) → Names q Y → D (H c) Y → R p q)
    (cases : (q : A) (Y : Set u) → Names q Y → (p : A)
           → ((c : Cand) → Names p (H c) → D (H c) Y → Access.Acc fe R R-prop p)
           → R p q → Access.Acc fe R R-prop p)
    (read : Access.Raw fe R R-prop → Cand)
    (lower : (q : A) (ks : Access.Preds fe R R-prop q → Access.Raw fe R R-prop)
           → (p : A) (r : R p q) → D (H (read (ks (p , r)))) (H (read (Access.roll q ks))))
    where

    open Access fe R R-prop

    --| The bounded-map statement, proved by induction on descent.
    Goal : {Z : Set u} → V Z → Set (lsuc u ⊔ k)
    Goal {Z} t = (Y : Set u) (f : V Y → V Z)
               → Pres f → ((w : V Y) → f w ◁ t) → (q : A) → Names q Y → Acc q

    step : {Z : Set u} (t : V Z) → ((s : V Z) → s ◁ t → Goal s) → Goal t
    step t ih Y f pr bd q nq = acc {q = q} (λ z →
      cases q Y nq (fst z) (descend (fst z)) (snd z))
      where
      descend : (p : A) (c : Cand) → Names p (H c) → D (H c) Y → Acc p
      descend p c np (e , i) =
        ih (f (bound i (lift e))) (bd (bound i (lift e))) (H c) (λ a → f (lift e a))
           (λ r → pr (lift-pres e r)) (λ a → pr (below i (lift e) a)) p np

    --| A name of a type whose trees are bounded is accessible.
    bounded : {Z : Set u} (t : V Z) → Goal t
    bounded = Desc.ind Goal step

    --| Every name of every type is accessible.
    accessible : (Y : Set u) (q : A) → Names q Y → Acc q
    accessible Y = bounded (bound i₀ (lift e)) Y (lift e) (lift-pres e) (below i₀ (lift e))
      where
      e = side-join Y left
      i₀ = side-join Y right

    --| The rank of an accessibility tree, as a type.
    G : Raw → Set u
    G s = H (read s)

    --| No name of the rank of an accessibility tree lies below its root.
    no-descent : (t : Raw) (q : A) → Fits q t → (p : A) → Names p (G t) → R p q → Empty
    no-descent (roll q k) .q (refl , h) p np r =
      cover (G (k (p , r))) (λ { (p' , np') →
        no-descent (k (p , r)) p (h (p , r)) p' np'
          (edge p' p (read (k (p , r))) np' np (lower q k p r)) })

    --| The sum of all ranks.
    total : Set u
    total = Σ A (λ p → Σ (Acc p) (λ a → grow (G (fst a))))

    inside : (p : A) (a : Acc p) → D (G (fst a)) total
    inside = tagged acc-prop (λ _ a → G (fst a))

    --| THEOREM: the total is named, its name is accessible, and its rank sits below it.
    contradiction : Empty
    contradiction = cover total (λ { (q , nq) → from q nq (accessible total q nq) })
      where
      from : (q : A) → Names q total → Acc q → Empty
      from q nq a = cover (G (fst a)) (λ { (p , np) →
        no-descent (fst a) q (snd a) p np (edge p q (read (fst a)) np nq (inside q a)) })

--| THE PROBE INSTANCE (§§2–4).
module Proof {u : Level} (fe : SmallFE u)
  (A : Set u) (dec : A → Pred u)
  (B : Set u) (El : B → Ω u)
  where

  open Trees A

  --| Truth of a label. The alphabet B of labels is arbitrary.
  E : B → Set u
  E b = fst (El b)

  E-prop : (b : B) → Prop₀ (E b)
  E-prop b = snd (El b)

  --| PROBES: a small family of the types the recursion will ever need to inspect.
  data Probe : Set u where
    tip : (b : A → B) → (Σ A (λ p → E (b p)) → Probe) → Probe

  --| The type a probe denotes.
  H : Probe → Set u
  H (tip b k) = Σ A (λ p → Σ (E (b p)) (λ r → grow (H (k (p , r)))))

  --| The relation labelled by m, and its accessibility.
  Rel : (A → A → B) → A → A → Set u
  Rel m p q = E (m p q)

  module At (m : A → A → B) = Access (all-to-sub fe A) (Rel m) (λ p q → E-prop (m p q))

  --| A small substitute for truncation: it eliminates into accessibility of labelled relations.
  --| It is NOT a truncation in general (take A = One and B empty).
  Squash : Set u → Set u
  Squash T = (m : A → A → B) (p : A) → (T → At.Acc m p) → At.Acc m p

  squash-prop : (T : Set u) → Prop₀ (Squash T)
  squash-prop T = pi-prop fe (λ m → pi-prop fe (λ p → pi-prop fe (λ _ → At.acc-prop m p)))

  unit : {T : Set u} → T → Squash T
  unit t = λ m p k → k t

  --| The profile of Y: X is (squashed) below Y.
  profile : Set u → Pred u
  profile Y X = Squash (D X Y) , squash-prop (D X Y)

  Same : A → Set u → Set u → Set u
  Same a Y X = (fst (dec a X) → fst (profile Y X)) × (fst (profile Y X) → fst (dec a X))

  --| "a names Y on the probes": a small proposition, since Probe is small.
  Names : A → Set u → Set u
  Names a Y = (t : Probe) → Same a Y (H t)

  --| THE HYPOTHESIS: every profile has, NOT-NOT, a name that is right on the probes.
  Cover : Set (lsuc u)
  Cover = (Y : Set u) → (Σ A (λ a → Names a Y) → Empty) → Empty

  --| It follows from NOT-NOT surjectivity of the decoder (Dense, in Base).
  dense-cover : Dense dec → Cover
  dense-cover surj Y no = surj (profile Y) (λ { (a , h) → no (a , λ t → snd (h (H t)) , fst (h (H t))) })

  witness : A → A → Set u
  witness p q = Σ Probe (λ t → Names p (H t) × fst (dec q (H t)))

  --| THE MATRIX.
  M : A → A → Set u
  M p q = Squash (witness p q)

  M-prop : (p q : A) → Prop₀ (M p q)
  M-prop p q = squash-prop (witness p q)

  --| MAIN THEOREM (obstruction): the matrix M has no simultaneous truth labels in B.
  --| No squashing operation is assumed: Squash above is built from accessibility.
  module Diagonal (cover : Cover) (m : A → A → B)
    (code : (p q : A) → (E (m p q) → M p q) × (M p q → E (m p q))) where

    open At m

    R : A → A → Set u
    R = Rel m

    --| A probe below a named type gives an edge (through the code of M).
    edge : {Y : Set u} (p q : A) (t : Probe) → Names p (H t) → Names q Y → D (H t) Y → R p q
    edge p q t np nq d = snd (code p q) (unit (t , np , snd (nq t) (unit d)))

    --| An edge is eliminated into accessibility: here Squash is used, and only here.
    cases : (q : A) (Y : Set u) → Names q Y → (p : A)
          → ((t : Probe) → Names p (H t) → D (H t) Y → Acc p) → R p q → Acc p
    cases q Y nq p k r =
      fst (code p q) r m p (λ { (t , np , dq) → fst (nq t) dq m p (k t np) })

    --| Every accessibility tree is read back as a probe.
    read : Raw → Probe
    read (roll q k) = tip (λ p → m p q) (λ z → read (k z))

    lower : (q : A) (k : Preds q → Raw)
          → (p : A) (r : R p q) → D (H (read (k (p , r)))) (H (read (roll q k)))
    lower q k p r = tagged (λ b → E-prop (m b q)) (λ b w → H (read (k (b , w)))) p r

    open Argument (all-to-sub fe A) R (λ p q → E-prop (m p q)) Names Probe H
      cover edge cases read lower public

  --| COROLLARY: B cannot hold chosen codes for the truth of all small propositions.
  --| In particular Omega has no small copy when the predicates are covered.
  no-codes : Cover → (c : (Q : Set u) → Prop₀ Q → B)
           → ((Q : Set u) (h : Prop₀ Q) → (E (c Q h) → Q) × (Q → E (c Q h)))
           → Empty
  no-codes cover c law = Diagonal.contradiction cover
    (λ p q → c (M p q) (M-prop p q)) (λ p q → law (M p q) (M-prop p q))

--| COROLLARY: with small funext alone, no small A has a chosen logical name for every predicate.
no-logical-copy : {u : Level} → SmallFE u → (A : Set u) (dec : A → Pred u) (enc : Pred u → A)
                → ((F : Pred u) (X : Set u)
                   → (fst (dec (enc F) X) → fst (F X)) × (fst (F X) → fst (dec (enc F) X)))
                → Empty
no-logical-copy fe A dec enc law =
  Proof.no-codes fe A dec A (λ a → dec a One)
    (Proof.dense-cover fe A dec A (λ a → dec a One)
      (λ F no → no (enc F , λ X → snd (law F X) , fst (law F X))))
    (λ Q h → enc (λ _ → Q , h))
    (λ Q h → law (λ _ → Q , h) One)
