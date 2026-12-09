{-# OPTIONS --safe --without-K #-}
-- Rotation maps and the zig-zag and tensor products.
--
-- A rotation map R : V × P → V × P sends (v, i) to (w, j) when the i-th
-- edge at v is the j-th edge at w; for undirected graphs R is an
-- involution. The zig-zag product of R and S : P × Q → P × Q moves within a
-- cloud by S, across clouds by R and within the new cloud by S, and
-- returns the two arrival ports in reverse order (`zigZag`). The tensor
-- product acts coordinatewise (`tensor`). Both preserve involutivity
-- (`zigZag-involutive`, `tensor-involutive`).
-- Provenance:
--   TauCeti e84b508324fd0391cea732ce74fb4c3d597edc83,
--   TauCeti/Combinatorics/Expanders/RotationMap/ZigZag.lean,
--   `TauCeti.zigZag`, `TauCeti.zigZag_involutive` (direct port).
--   The spectral bound `TauCeti.secondEigenvalue_zigZag_le` is not ported.
-- Reference: O. Reingold, S. Vadhan, A. Wigderson, "Entropy waves, the
-- zig-zag graph product, and new constant-degree expanders", Ann. Math.
-- 155 (2002), Definition 3.1, arXiv:math/0406038.
module Graph.RotationMap where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality

Involutive : ∀ {a} {A : Set a} → (A → A) → Set a
Involutive f = ∀ x → f (f x) ≡ x

module _ {v p q} {V : Set v} {P : Set p} {Q : Set q} where

  zigZag : (V × P → V × P) → (P × Q → P × Q) → (V × P) × (Q × Q) → (V × P) × (Q × Q)
  zigZag R S ((v , k) , (i , j)) =
    let (k′ , i′) = S (k , i)
        (w , l′) = R (v , k′)
        (l , j′) = S (l′ , j)
    in (w , l) , (j′ , i′)

  zigZag-involutive : ∀ {R S} → Involutive R → Involutive S → Involutive (zigZag R S)
  zigZag-involutive {R} {S} invR invS ((v , k) , (i , j))
    with S (k , i) in s₁
  ... | (k′ , i′) with R (v , k′) in r
  ... | (w , l′) with S (l′ , j) in s₂
  ... | (l , j′)
    rewrite sym s₂ | invS (l′ , j) | sym r | invR (v , k′) | sym s₁ | invS (k , i) = refl

module _ {a b p q} {A : Set a} {B : Set b} {P : Set p} {Q : Set q} where

  tensor : (A × P → A × P) → (B × Q → B × Q) → (A × B) × (P × Q) → (A × B) × (P × Q)
  tensor R S ((a , b) , (i , j)) =
    let (a′ , i′) = R (a , i)
        (b′ , j′) = S (b , j)
    in (a′ , b′) , (i′ , j′)

  tensor-involutive : ∀ {R S} → Involutive R → Involutive S → Involutive (tensor R S)
  tensor-involutive {R} {S} invR invS ((a , b) , (i , j))
    with R (a , i) in r | S (b , j) in s
  ... | (a′ , i′) | (b′ , j′) rewrite sym r | sym s | invR (a , i) | invS (b , j) = refl
