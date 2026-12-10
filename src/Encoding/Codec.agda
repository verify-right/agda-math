{-# OPTIONS --safe --without-K #-}
-- Canonical prefix codecs over lists of symbols.
--
-- A codec for A encodes values as symbol lists and parses a prefix of the
-- input, returning the value and the rest (`Codec`). Two laws:
--   * `roundtrip`: decode (encode a ++ rest) = just (a , rest);
--   * `canonical`: decode s = just (a , rest) only if s = encode a ++ rest,
--     so every accepted input is the unique encoding of its value
--     (no malleability).
-- Both laws are closed under the combinators: one symbol (`symbol`),
-- pairs (`_⊗_`), tagged alternatives with distinct tags (`_⊕_`), and
-- length-prefixed lists (`list`). Encoders are injective
-- (`encode-injective`), as a consequence of `roundtrip`.
-- Elementary; prefix-free codes in the sense of `Words.PrefixCode`.
module Encoding.Codec (S : Set) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

record Codec (A : Set) : Set where
  field
    encode : A → List S
    decode : List S → Maybe (A × List S)
    roundtrip : ∀ a rest → decode (encode a ++ rest) ≡ just (a , rest)
    canonical : ∀ s a rest → decode s ≡ just (a , rest) → s ≡ encode a ++ rest
open Codec public

encode-injective : ∀ {A} (C : Codec A) {a b} → encode C a ≡ encode C b → a ≡ b
encode-injective C {a} {b} e = cong proj₁ (just-injective (trans (sym (roundtrip C a [])) (trans (cong (λ s → decode C (s ++ [])) e) (roundtrip C b []))))
  where
  just-injective : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  just-injective refl = refl

------------------------------------------------------------------------
-- One symbol.

symbol : Codec S
symbol = record
  { encode = λ x → x ∷ []
  ; decode = λ { [] → nothing ; (x ∷ s) → just (x , s) }
  ; roundtrip = λ a rest → refl
  ; canonical = λ { (x ∷ s) .x .s refl → refl } }

------------------------------------------------------------------------
-- Pairs.

private
  -- Parse with C, then continue on the rest.
  bind : ∀ {A B : Set} → Maybe (A × List S) → (A → List S → Maybe (B × List S)) → Maybe (B × List S)
  bind nothing k = nothing
  bind (just (a , s)) k = k a s

  bind-just : ∀ {A B : Set} (m : Maybe (A × List S)) (k : A → List S → Maybe (B × List S)) {b rest} →
    bind m k ≡ just (b , rest) → Σ A (λ a → Σ (List S) (λ s → m ≡ just (a , s) × k a s ≡ just (b , rest)))
  bind-just (just (a , s)) k e = a , s , refl , e

  map-just : ∀ {A B : Set} → (A → B) → Maybe (A × List S) → Maybe (B × List S)
  map-just f nothing = nothing
  map-just f (just (a , s)) = just (f a , s)

infixr 2 _⊗_
_⊗_ : ∀ {A B} → Codec A → Codec B → Codec (A × B)
_⊗_ {A} {B} CA CB = record
  { encode = λ (a , b) → encode CA a ++ encode CB b
  ; decode = dec
  ; roundtrip = rt
  ; canonical = can }
  where
  dec : List S → Maybe ((A × B) × List S)
  dec s = bind (decode CA s) (λ a s′ → bind (decode CB s′) (λ b s″ → just ((a , b) , s″)))
  rt : ∀ p rest → dec ((encode CA (proj₁ p) ++ encode CB (proj₂ p)) ++ rest) ≡ just (p , rest)
  rt (a , b) rest rewrite ++-assoc (encode CA a) (encode CB b) rest
                        | roundtrip CA a (encode CB b ++ rest) | roundtrip CB b rest = refl
  can : ∀ s p rest → dec s ≡ just (p , rest) → s ≡ (encode CA (proj₁ p) ++ encode CB (proj₂ p)) ++ rest
  can s (a , b) rest e with bind-just (decode CA s) _ e
  ... | a′ , s′ , ea , e′ with bind-just (decode CB s′) _ e′
  ...   | b′ , s″ , eb , refl = trans (canonical CA s a s′ ea) (trans (cong (encode CA a ++_) (canonical CB s′ b rest eb))
          (sym (++-assoc (encode CA a) (encode CB b) rest)))

------------------------------------------------------------------------
-- Tagged alternatives.

module Tagged (left right : S) (tag? : ∀ x → (x ≡ left) ⊎ (x ≡ right) ⊎ ((x ≡ left → ⊥) × (x ≡ right → ⊥)))
  (distinct : left ≡ right → ⊥) where

  infixr 1 _⊕_
  _⊕_ : ∀ {A B} → Codec A → Codec B → Codec (A ⊎ B)
  _⊕_ {A} {B} CA CB = record
    { encode = enc
    ; decode = dec
    ; roundtrip = rt
    ; canonical = can }
    where
    enc : A ⊎ B → List S
    enc (inj₁ a) = left ∷ encode CA a
    enc (inj₂ b) = right ∷ encode CB b
    branch : ∀ x → (x ≡ left) ⊎ (x ≡ right) ⊎ _ → List S → Maybe ((A ⊎ B) × List S)
    branch x (inj₁ _) s = map-just inj₁ (decode CA s)
    branch x (inj₂ (inj₁ _)) s = map-just inj₂ (decode CB s)
    branch x (inj₂ (inj₂ _)) s = nothing
    dec : List S → Maybe ((A ⊎ B) × List S)
    dec [] = nothing
    dec (x ∷ s) = branch x (tag? x) s
    rt : ∀ v rest → dec (enc v ++ rest) ≡ just (v , rest)
    rt (inj₁ a) rest with tag? left
    ... | inj₁ _ rewrite roundtrip CA a rest = refl
    ... | inj₂ (inj₁ e) = ⊥-elim (distinct e)
    ... | inj₂ (inj₂ (ne , _)) = ⊥-elim (ne refl)
    rt (inj₂ b) rest with tag? right
    ... | inj₁ e = ⊥-elim (distinct (sym e))
    ... | inj₂ (inj₁ _) rewrite roundtrip CB b rest = refl
    ... | inj₂ (inj₂ (_ , ne)) = ⊥-elim (ne refl)
    map-just-inv₁ : ∀ m v rest → map-just inj₁ m ≡ just (v , rest) → Σ A (λ a → v ≡ inj₁ a × m ≡ just (a , rest))
    map-just-inv₁ (just (a , s)) .(inj₁ a) .s refl = a , refl , refl
    map-just-inv₂ : ∀ m v rest → map-just inj₂ m ≡ just (v , rest) → Σ B (λ b → v ≡ inj₂ b × m ≡ just (b , rest))
    map-just-inv₂ (just (b , s)) .(inj₂ b) .s refl = b , refl , refl
    can : ∀ s v rest → dec s ≡ just (v , rest) → s ≡ enc v ++ rest
    can (x ∷ s) v rest e with tag? x
    ... | inj₁ refl with map-just-inv₁ (decode CA s) v rest e
    ...   | a , refl , ea = cong (left ∷_) (canonical CA s a rest ea)
    can (x ∷ s) v rest e | inj₂ (inj₁ refl) with map-just-inv₂ (decode CB s) v rest e
    ...   | b , refl , eb = cong (right ∷_) (canonical CB s b rest eb)

------------------------------------------------------------------------
-- Length-prefixed lists, for any codec of lengths.

module Lists (lengthCodec : Codec ℕ) where

  list : ∀ {A} → Codec A → Codec (List A)
  list {A} C = record
    { encode = λ xs → encode lengthCodec (length xs) ++ items xs
    ; decode = dec
    ; roundtrip = rt
    ; canonical = can }
    where
    items : List A → List S
    items [] = []
    items (x ∷ xs) = encode C x ++ items xs
    many : ℕ → List S → Maybe (List A × List S)
    many zero s = just ([] , s)
    many (suc n) s = bind (decode C s) (λ a s′ → bind (many n s′) (λ as s″ → just (a ∷ as , s″)))
    dec : List S → Maybe (List A × List S)
    dec s = bind (decode lengthCodec s) many
    many-rt : ∀ xs rest → many (length xs) (items xs ++ rest) ≡ just (xs , rest)
    many-rt [] rest = refl
    many-rt (x ∷ xs) rest rewrite ++-assoc (encode C x) (items xs) rest | roundtrip C x (items xs ++ rest) | many-rt xs rest = refl
    rt : ∀ xs rest → dec ((encode lengthCodec (length xs) ++ items xs) ++ rest) ≡ just (xs , rest)
    rt xs rest rewrite ++-assoc (encode lengthCodec (length xs)) (items xs) rest
                     | roundtrip lengthCodec (length xs) (items xs ++ rest) = many-rt xs rest
    many-can : ∀ n s xs rest → many n s ≡ just (xs , rest) → (length xs ≡ n) × (s ≡ items xs ++ rest)
    many-can zero s .[] .s refl = refl , refl
    many-can (suc n) s xs rest e with bind-just (decode C s) _ e
    ... | a , s′ , ea , e′ with bind-just (many n s′) _ e′
    ...   | as , s″ , eas , refl with many-can n s′ as rest eas
    ...     | refl , refl = refl , trans (canonical C s a s′ ea) (sym (++-assoc (encode C a) (items as) rest))
    can : ∀ s xs rest → dec s ≡ just (xs , rest) → s ≡ (encode lengthCodec (length xs) ++ items xs) ++ rest
    can s xs rest e with bind-just (decode lengthCodec s) _ e
    ... | n , s′ , en , e′ with many-can n s′ xs rest e′
    ...   | refl , refl = trans (canonical lengthCodec s (length xs) s′ en) (sym (++-assoc (encode lengthCodec (length xs)) (items xs) rest))
