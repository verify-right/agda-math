{-# OPTIONS --safe --without-K #-}
-- The Gilbert bound for binary constant-weight codes, with the greedy code.
--
-- Let layer n S be the words of length n and weight S. Two words of the
-- layer differ in an even number of positions: y is at distance 2i from c
-- exactly when y clears i ones of c and sets i zeros. By
-- `Codes.ExchangeProfile`, at most
--   cw-vol n S e = Σ_{i ≤ e} C(S, i) · C(n − S, i)
-- words of the layer lie within distance 2e of a fixed word (`ball-bound`;
-- exactly that many, `ball-exact`).
-- Scanning the layer and keeping words at distance > 2e from all kept words
-- (`Codes.GreedyPacking` with Close = distance ≤ 2e) gives a code with
--   C(n, S) ≤ |code| · cw-vol n S e          (`constant-weight-gilbert`,
--                                              `layer-size`).
-- Reference: R. L. Graham and N. J. A. Sloane, "Lower bounds for constant
-- weight codes", IEEE Trans. Inform. Theory 26 (1980), 37–43
-- (the Gilbert-type bound A(n, 2e + 2, S) ≥ C(n, S) / cw-vol n S e).
module Codes.ConstantWeightGilbert where

open import Data.Bool.Base using (if_then_else_; false)
open import Data.List.Base using (List; []; _∷_; filter; length)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (replicate; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.List.Membership.Propositional.Properties using (∈-filter⁻)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Relation.Binary.PropositionalEquality
open import Combinatorics.SubsetRank using (C)
open import Codes.Plotkin using (Word; ind; dist; dist-self; dist-comm; Σ; Σ-cong; Σ-+)
open import Codes.HammingBound using (words; Σ-mono; Σ-const)
open import Codes.ExchangeProfile
import Codes.GreedyPacking as GreedyPacking

-- Σ_{i ≤ e} f i.
upto : ℕ → (ℕ → ℕ) → ℕ
upto zero f = f 0
upto (suc e) f = upto e f + f (suc e)

upto-term : ∀ {L} e (f : ℕ → ℕ) → L ≤ e → f L ≤ upto e f
upto-term zero f z≤n = ≤-refl
upto-term {L} (suc e) f le with L ≟ suc e
... | yes refl = m≤n+m _ _
... | no ne = ≤-trans (upto-term e f (≤-pred (≤∧≢⇒< le ne))) (m≤m+n _ _)

Σ-upto : ∀ {a} {A : Set a} (xs : List A) e (g : A → ℕ → ℕ) →
  Σ xs (λ y → upto e (g y)) ≡ upto e (λ i → Σ xs (λ y → g y i))
Σ-upto xs zero g = refl
Σ-upto xs (suc e) g =
  trans (Σ-+ xs (λ y → upto e (g y)) (λ y → g y (suc e))) (cong (_+ Σ xs (λ y → g y (suc e))) (Σ-upto xs e g))

Σ-filter : ∀ {a p} {A : Set a} {P : A → Set p} (P? : ∀ x → Dec (P x)) xs (f : A → ℕ) →
  Σ (filter P? xs) f ≡ Σ xs (λ x → if does (P? x) then f x else 0)
Σ-filter P? [] f = refl
Σ-filter P? (x ∷ xs) f with P? x
... | yes _ = cong (f x +_) (Σ-filter P? xs f)
... | no _ = Σ-filter P? xs f

eq-refl : ∀ a → eq a a ≡ 1
eq-refl zero = refl
eq-refl (suc a) = eq-refl a

-- Words of length n and weight S.
layer : ∀ n → ℕ → List (Word n)
layer n S = filter (λ y → ones y ≟ S) (words n)

-- Σ_{i ≤ e} C(S, i) · C(n − S, i).
cw-vol : ℕ → ℕ → ℕ → ℕ
cw-vol n S e = upto e (λ i → C S i * C (n ∸ S) i)

private
  zeros-∸ : ∀ {n} (c : Word n) → zeros c ≡ n ∸ ones c
  zeros-∸ {n} c = sym (trans (cong (_∸ ones c) (sym (ones+zeros c))) (m+n∸m≡n (ones c) (zeros c)))

  -- y in the layer of c and within distance 2e: y clears and sets L ≤ e positions.
  exchanged : ∀ {n e} (c y : Word n) → ones y ≡ ones c → dist c y ≤ 2 * e →
              lost c y ≡ gained c y × lost c y ≤ e
  exchanged {e = e} c y same close = balanced , half
    where
    balanced : lost c y ≡ gained c y
    balanced = +-cancelˡ-≡ (ones c) _ _ (trans (cong (_+ lost c y) (sym same)) (ones-exchange c y))
    half : lost c y ≤ e
    half = *-cancelˡ-≤ 2 (subst (_≤ 2 * e)
      (trans (dist-split c y) (trans (cong (lost c y +_) (sym balanced)) (cong (lost c y +_) (sym (+-identityʳ _)))))
      close)

  eq-apart : ∀ a b → a ≢ b → eq a b ≡ 0
  eq-apart zero zero ne = ⊥-elim (ne refl)
  eq-apart zero (suc b) _ = refl
  eq-apart (suc a) zero _ = refl
  eq-apart (suc a) (suc b) ne = eq-apart a b (λ p → ne (cong suc p))

  eq-sym : ∀ a b → eq a b ≡ eq b a
  eq-sym zero zero = refl
  eq-sym zero (suc b) = refl
  eq-sym (suc a) zero = refl
  eq-sym (suc a) (suc b) = eq-sym a b

  -- Σ_{i ≤ e} [L = i][G = i] = [L ≤ e]·[L = G].
  upto-eq : ∀ e L G → upto e (λ i → eq L i * eq G i) ≡ (if does (L ≤? e) then eq L G else 0)
  upto-eq zero zero G = trans (+-identityʳ _) (eq-sym G 0)
  upto-eq zero (suc L) G = refl
  upto-eq (suc e) L G = trans (cong (_+ eq L (suc e) * eq G (suc e)) (upto-eq e L G)) (step (L ≤? e) (L ≤? suc e))
    where
    step : (a : Dec (L ≤ e)) (b : Dec (L ≤ suc e)) →
           (if does a then eq L G else 0) + eq L (suc e) * eq G (suc e) ≡ (if does b then eq L G else 0)
    step (yes a) (yes b) = trans (cong (λ x → eq L G + x * eq G (suc e)) (eq-apart L (suc e) (λ p → 1+n≰n (subst (_≤ e) p a))))
                                 (+-identityʳ _)
    step (yes a) (no ¬b) = ⊥-elim (¬b (m≤n⇒m≤1+n a))
    step (no ¬a) (yes b) with m≤n⇒m<n∨m≡n b
    ... | inj₁ lt = ⊥-elim (¬a (≤-pred lt))
    ... | inj₂ refl = trans (cong (_* eq G (suc e)) (eq-refl L)) (trans (+-identityʳ _) (eq-sym G L))
    step (no ¬a) (no ¬b) = cong (λ x → x * eq G (suc e)) (eq-apart L (suc e) (λ p → ¬b (≤-reflexive p)))

module _ {n : ℕ} (S e : ℕ) where

  private
    module G = GreedyPacking {A = Word n} (λ c y → dist c y ≤ 2 * e) (λ c y → dist c y ≤? 2 * e)
      (λ {c} → subst (_≤ 2 * e) (sym (dist-self c)) z≤n) (λ {c} {y} p → subst (_≤ 2 * e) (dist-comm c y) p)

    term : Word n → Word n → ℕ → ℕ
    term c y i = eq (lost c y) i * eq (gained c y) i

  -- The bound is attained: the ball has exactly cw-vol n S e words.
  private
    exact : ∀ (c y : Word n) → ones c ≡ S → (w : Dec (ones y ≡ S)) (d : Dec (dist c y ≤ 2 * e))
            (le : Dec (lost c y ≤ e)) →
            (if does w then (if does d then 1 else 0) else 0) ≡ (if does le then eq (lost c y) (gained c y) else 0)
    exact c y cS (yes yS) (yes close) le with exchanged {e = e} c y (trans yS (sym cS)) close
    exact c y cS (yes yS) (yes close) (yes _) | bal , _ = sym (trans (cong (eq (lost c y)) (sym bal)) (eq-refl (lost c y)))
    exact c y cS (yes yS) (yes close) (no ¬le) | _ , small = ⊥-elim (¬le small)
    exact c y cS (yes yS) (no far) (yes le) = sym (eq-apart _ _ (λ bal → far (twice bal le)))
      where
      twice : lost c y ≡ gained c y → lost c y ≤ e → dist c y ≤ 2 * e
      twice bal le = subst (_≤ 2 * e)
        (sym (trans (dist-split c y) (trans (cong (lost c y +_) (sym bal)) (cong (lost c y +_) (sym (+-identityʳ _))))))
        (*-monoʳ-≤ 2 le)
    exact c y cS (yes _) (no _) (no _) = refl
    exact c y cS (no ¬yS) d (yes _) = sym (eq-apart _ _ (λ bal → ¬yS
      (trans (+-cancelʳ-≡ (lost c y) (ones y) (ones c) (trans (ones-exchange c y) (cong (ones c +_) (sym bal)))) cS)))
    exact c y cS (no _) d (no _) = refl

  ball-exact : ∀ (c : Word n) → ones c ≡ S → G.ball (layer n S) c ≡ cw-vol n S e
  ball-exact c cS = begin
    Σ (layer n S) (G.indicator (layer n S) c)
      ≡⟨ Σ-filter (λ y → ones y ≟ S) (words n) _ ⟩
    Σ (words n) (λ y → if does (ones y ≟ S) then G.indicator (layer n S) c y else 0)
      ≡⟨ Σ-cong (words n) (λ y → trans (exact c y cS (ones y ≟ S) (dist c y ≤? 2 * e) (lost c y ≤? e))
           (sym (upto-eq e (lost c y) (gained c y)))) ⟩
    Σ (words n) (λ y → upto e (term c y))
      ≡⟨ Σ-upto (words n) e (term c) ⟩
    upto e (λ i → profile c i i)
      ≡⟨ upto-cong′ e (λ i → trans (profile-count c i i) (cong₂ (λ a b → C a i * C b i) cS (trans (zeros-∸ c) (cong (n ∸_) cS)))) ⟩
    cw-vol n S e ∎
    where
    open ≡-Reasoning
    upto-cong′ : ∀ e {f g : ℕ → ℕ} → (∀ i → f i ≡ g i) → upto e f ≡ upto e g
    upto-cong′ zero eq′ = eq′ 0
    upto-cong′ (suc e) eq′ = cong₂ _+_ (upto-cong′ e eq′) (eq′ (suc e))

  ball-bound : ∀ (c : Word n) → ones c ≡ S → G.ball (layer n S) c ≤ cw-vol n S e
  ball-bound c cS = ≤-reflexive (ball-exact c cS)

  code : List (Word n)
  code = G.code (layer n S)

  constant-weight-gilbert : AllPairs (λ c y → 2 * e < dist c y) code × length (layer n S) ≤ length code * cw-vol n S e
  constant-weight-gilbert =
    AllPairs.map ≰⇒> (G.code-separated (layer n S)) ,
    G.packing-bound (layer n S) (cw-vol n S e)
      (λ {c} m → ball-bound c (proj₂ (∈-filter⁻ (λ y → ones y ≟ S) {xs = words n} (G.code-⊆ (layer n S) m))))

------------------------------------------------------------------------
-- Layer size: |layer n S| = C(n, S), the exchange-profile count
-- (i, j) = (0, S) at the zero word.

private
  eq-dec : ∀ a b (d : Dec (a ≡ b)) → (if does d then 1 else 0) ≡ eq a b
  eq-dec a b (yes refl) = sym (eq-refl a)
  eq-dec a b (no ne) = sym (eq-apart a b ne)

  zero-word : ∀ n → Word n
  zero-word n = replicate n false

  from-zero : ∀ {n} (y : Word n) → lost (zero-word n) y ≡ 0 × gained (zero-word n) y ≡ ones y
  from-zero [] = refl , refl
  from-zero (b ∷ y) with from-zero y
  ... | l , g = l , cong (ind b +_) g

  ones-zero : ∀ n → ones (zero-word n) ≡ 0 × zeros (zero-word n) ≡ n
  ones-zero zero = refl , refl
  ones-zero (suc n) with ones-zero n
  ... | o , z = o , cong suc z

layer-size : ∀ n S → length (layer n S) ≡ C n S
layer-size n S = begin
  length (layer n S)
    ≡⟨ sym (trans (Σ-const (layer n S) 1) (*-identityʳ _)) ⟩
  Σ (layer n S) (λ _ → 1)
    ≡⟨ Σ-filter (λ y → ones y ≟ S) (words n) (λ _ → 1) ⟩
  Σ (words n) (λ y → if does (ones y ≟ S) then 1 else 0)
    ≡⟨ Σ-cong (words n) (λ y → trans (eq-dec (ones y) S (ones y ≟ S))
         (trans (cong (λ g → eq g S) (sym (proj₂ (from-zero y)))) (sym (*-identityˡ _)))) ⟩
  Σ (words n) (λ y → eq 0 0 * eq (gained (zero-word n) y) S)
    ≡⟨ Σ-cong (words n) (λ y → cong (λ l → eq l 0 * eq (gained (zero-word n) y) S) (sym (proj₁ (from-zero y)))) ⟩
  profile (zero-word n) 0 S
    ≡⟨ profile-count (zero-word n) 0 S ⟩
  C (ones (zero-word n)) 0 * C (zeros (zero-word n)) S
    ≡⟨ cong (λ z → C (ones (zero-word n)) 0 * C z S) (proj₂ (ones-zero n)) ⟩
  C n S + 0
    ≡⟨ +-identityʳ _ ⟩
  C n S ∎
  where open ≡-Reasoning
