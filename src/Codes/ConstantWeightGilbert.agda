{-# OPTIONS --safe --without-K #-}
-- The Gilbert bound for binary constant-weight codes, with the greedy code.
--
-- Let layer n S be the words of length n and weight S. Two words of the
-- layer differ in an even number of positions: y is at distance 2i from c
-- exactly when y clears i ones of c and sets i zeros. By
-- `Codes.ExchangeProfile`, at most
--   cw-vol n S e = Σ_{i ≤ e} C(S, i) · C(n − S, i)
-- words of the layer lie within distance 2e of a fixed word (`ball-bound`).
-- Scanning the layer and keeping words at distance > 2e from all kept words
-- (`Codes.GreedyPacking` with Close = distance ≤ 2e) gives a code with
--   C(n, S) ≤ |code| · cw-vol n S e          (`constant-weight-gilbert`).
-- Reference: R. L. Graham and N. J. A. Sloane, "Lower bounds for constant
-- weight codes", IEEE Trans. Inform. Theory 26 (1980), 37–43
-- (the Gilbert-type bound A(n, 2e + 2, S) ≥ C(n, S) / cw-vol n S e).
module Codes.ConstantWeightGilbert where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; filter; length)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_; proj₂)
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.List.Membership.Propositional.Properties using (∈-filter⁻)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality
open import Combinatorics.SubsetRank using (C)
open import Codes.Plotkin using (Word; dist; dist-self; dist-comm; Σ; Σ-cong; Σ-+)
open import Codes.HammingBound using (words; Σ-mono)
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

module _ {n : ℕ} (S e : ℕ) where

  private
    module G = GreedyPacking {A = Word n} (λ c y → dist c y ≤ 2 * e) (λ c y → dist c y ≤? 2 * e)
      (λ {c} → subst (_≤ 2 * e) (sym (dist-self c)) z≤n) (λ {c} {y} p → subst (_≤ 2 * e) (dist-comm c y) p)

    term : Word n → Word n → ℕ → ℕ
    term c y i = eq (lost c y) i * eq (gained c y) i

    hit : ∀ (c y : Word n) → lost c y ≡ gained c y → term c y (lost c y) ≡ 1
    hit c y bal = cong₂ _*_ (eq-refl (lost c y)) (trans (cong (λ g → eq g (lost c y)) (sym bal)) (eq-refl (lost c y)))

    point : ∀ (c y : Word n) → ones c ≡ S → (w : Dec (ones y ≡ S)) (d : Dec (dist c y ≤ 2 * e)) →
            (if does w then (if does d then 1 else 0) else 0) ≤ upto e (term c y)
    point c y cS (yes yS) (yes close) with exchanged {e = e} c y (trans yS (sym cS)) close
    ... | bal , small = subst (_≤ upto e (term c y)) (hit c y bal) (upto-term e (term c y) small)
    point c y cS (yes _) (no _) = z≤n
    point c y cS (no _) d = z≤n

  ball-bound : ∀ (c : Word n) → ones c ≡ S → G.ball (layer n S) c ≤ cw-vol n S e
  ball-bound c cS = begin
    Σ (layer n S) (G.indicator (layer n S) c)
      ≡⟨ Σ-filter (λ y → ones y ≟ S) (words n) _ ⟩
    Σ (words n) (λ y → if does (ones y ≟ S) then G.indicator (layer n S) c y else 0)
      ≤⟨ Σ-mono (words n) (λ y → point c y cS (ones y ≟ S) (dist c y ≤? 2 * e)) ⟩
    Σ (words n) (λ y → upto e (term c y))
      ≡⟨ Σ-upto (words n) e (term c) ⟩
    upto e (profile′ c)
      ≡⟨ upto-cong e (λ i → trans (profile-count c i i) (cong₂ (λ a b → C a i * C b i) cS (trans (zeros-∸ c) (cong (n ∸_) cS)))) ⟩
    cw-vol n S e ∎
    where
    open ≤-Reasoning
    profile′ : Word n → ℕ → ℕ
    profile′ c i = profile c i i
    upto-cong : ∀ e {f g : ℕ → ℕ} → (∀ i → f i ≡ g i) → upto e f ≡ upto e g
    upto-cong zero eq′ = eq′ 0
    upto-cong (suc e) eq′ = cong₂ _+_ (upto-cong e eq′) (eq′ (suc e))

  code : List (Word n)
  code = G.code (layer n S)

  constant-weight-gilbert : AllPairs (λ c y → 2 * e < dist c y) code × length (layer n S) ≤ length code * cw-vol n S e
  constant-weight-gilbert =
    AllPairs.map ≰⇒> (G.code-separated (layer n S)) ,
    G.packing-bound (layer n S) (cw-vol n S e)
      (λ {c} m → ball-bound c (proj₂ (∈-filter⁻ (λ y → ones y ≟ S) {xs = words n} (G.code-⊆ (layer n S) m))))
