------------------------------------------------------------------------
-- Separation algebras, separating conjunction and the frame rule
--
-- A separation algebra is a partial commutative monoid, given here as a
-- ternary relation  a • b ≃ c  ("a and b are disjoint and combine to
-- c") with a unit, commutativity and associativity.  Assertions are
-- predicates on resources; P ∗ Q holds of c if c splits into a part
-- satisfying P and a part satisfying Q.
--
--   * ∗-comm, ∗-assocˡ, ∗-assocʳ, emp-∗, ∗-emp, ∗-mono : the assertion
--     logic forms a commutative monoid up to entailment;
--   * frame : if a command (a relation on resources) has the frame
--     property, every triple {P} c {Q} extends to {P ∗ R} c {Q ∗ R}.
--
-- The triples are partial-correctness triples without fault states.
-- The frame property is the "frame" half of locality in Calcagno,
-- O'Hearn and Yang; the safety-monotonicity half is unnecessary without
-- faults.
--
-- References: C. Calcagno, P. W. O'Hearn and H. Yang, "Local action and
-- abstract separation logic", LICS 2007, doi:10.1109/LICS.2007.30,
-- Definition 3 and Theorem 6 (frame rule); J. C. Reynolds, "Separation
-- logic: a logic for shared mutable data structures", LICS 2002,
-- doi:10.1109/LICS.2002.1029817.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Semantics.Separation where

open import Level using (Level; _⊔_; suc)
open import Data.Product.Base using (Σ-syntax; ∃; _×_; _,_)
open import Relation.Unary using (Pred; _⊆_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

record SepAlg r ℓ : Set (suc (r ⊔ ℓ)) where
  infix 4 _•_≃_
  field
    Res    : Set r
    _•_≃_  : Res → Res → Res → Set ℓ
    ε      : Res
    unitˡ  : ∀ a → ε • a ≃ a
    unit-inv : ∀ {a c} → ε • a ≃ c → a ≡ c
    comm   : ∀ {a b c} → a • b ≃ c → b • a ≃ c
    -- (a • b) • d ≃ e  ⇒  a • (b • d) ≃ e
    assoc  : ∀ {a b ab d e} → a • b ≃ ab → ab • d ≃ e →
             Σ[ bd ∈ Res ] b • d ≃ bd × a • bd ≃ e

module Logic {r ℓ} (S : SepAlg r ℓ) where
  open SepAlg S

  Assert : ∀ p → Set (r ⊔ suc p)
  Assert p = Pred Res p

  emp : Assert r
  emp a = a ≡ ε

  infixr 7 _∗_
  _∗_ : ∀ {p q} → Assert p → Assert q → Assert (r ⊔ ℓ ⊔ p ⊔ q)
  (P ∗ Q) c = Σ[ a ∈ Res ] Σ[ b ∈ Res ] a • b ≃ c × P a × Q b

  private variable
    p q t : Level
    P P′ Q Q′ R : Assert p

  ∗-comm : (P ∗ Q) ⊆ (Q ∗ P)
  ∗-comm (a , b , j , pa , qb) = b , a , comm j , qb , pa

  ∗-assocˡ : ((P ∗ Q) ∗ R) ⊆ (P ∗ (Q ∗ R))
  ∗-assocˡ (ab , d , j , (a , b , j′ , pa , qb) , rd) =
    let (bd , jbd , jabd) = assoc j′ j in a , bd , jabd , pa , b , d , jbd , qb , rd

  ∗-assocʳ : (P ∗ (Q ∗ R)) ⊆ ((P ∗ Q) ∗ R)
  ∗-assocʳ (a , bd , j , pa , (b , d , j′ , qb , rd)) =
    let (x , jba , jdx) = assoc (comm j′) (comm j)
    in x , d , comm jdx , (a , b , comm jba , pa , qb) , rd

  ∗-mono : P ⊆ P′ → Q ⊆ Q′ → (P ∗ Q) ⊆ (P′ ∗ Q′)
  ∗-mono f g (a , b , j , pa , qb) = a , b , j , f pa , g qb

  emp-∗ : (emp ∗ P) ⊆ P
  emp-∗ {P = P} (a , b , j , refl , pb) with unit-inv j
  ... | refl = pb

  ∗-emp : (P ∗ emp) ⊆ P
  ∗-emp x = emp-∗ (∗-comm x)

  emp-intro : P ⊆ (emp ∗ P)
  emp-intro pa = ε , _ , unitˡ _ , refl , pa

  ----------------------------------------------------------------------
  -- Commands, triples and the frame rule

  Command : ∀ c → Set (r ⊔ suc c)
  Command c = Res → Res → Set c

  Triple : ∀ {c} → Assert p → Command c → Assert q → Set (r ⊔ p ⊔ q ⊔ c)
  Triple P C Q = ∀ {s s′} → P s → C s s′ → Q s′

  -- Running C on a larger state only changes the part it would change
  -- on a smaller one.
  FrameProperty : ∀ {c} → Command c → Set (r ⊔ ℓ ⊔ c)
  FrameProperty C = ∀ {a f s s′} → a • f ≃ s → C s s′ →
                    Σ[ a′ ∈ Res ] C a a′ × a′ • f ≃ s′

  frame : ∀ {c} {C : Command c} {P : Assert p} {Q : Assert q} (R : Assert t) →
          FrameProperty C → Triple P C Q → Triple (P ∗ R) C (Q ∗ R)
  frame R local triple (a , f , j , pa , rf) run =
    let (a′ , run′ , j′) = local j run in a′ , f , j′ , triple pa run′ , rf

  -- Sequential composition and consequence.
  _⨾_ : ∀ {c d} → Command c → Command d → Command (r ⊔ c ⊔ d)
  (C ⨾ D) s s″ = Σ[ s′ ∈ Res ] C s s′ × D s′ s″

  seq : ∀ {c d} {C : Command c} {D : Command d} {P : Assert p} {Q : Assert q}
          {R : Assert t} → Triple P C Q → Triple Q D R → Triple P (C ⨾ D) R
  seq tc td p (s′ , c , d) = td (tc p c) d

  frame-⨾ : ∀ {c d} {C : Command c} {D : Command d} →
            FrameProperty C → FrameProperty D → FrameProperty (C ⨾ D)
  frame-⨾ lc ld j (s′ , c , d) =
    let (a′ , c′ , j′) = lc j c
        (a″ , d′ , j″) = ld j′ d
    in a″ , (a′ , c′ , d′) , j″

  consequence : ∀ {c} {C : Command c} {P P′ : Assert p} {Q Q′ : Assert q} →
                P′ ⊆ P → Q ⊆ Q′ → Triple P C Q → Triple P′ C Q′
  consequence pre post t p c = post (t (pre p) c)
