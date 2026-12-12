{-# OPTIONS --safe --without-K #-}

-- A triangle with a loop at vertex 0: degrees 4, 2, 2 sum to 2 · 4.
module Graph.HandshakeExample where

open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (_∷_; [])
import Data.List.Base
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Graph.Handshake

edges : Data.List.Base.List (Edge 3)
edges = (zero , suc zero) ∷ (suc zero , suc (suc zero)) ∷ (suc (suc zero) , zero) ∷ (zero , zero) ∷ []

degree-zero : degree {3} edges zero ≡ 4
degree-zero = refl

total : Σ (degree {3} edges) ≡ 8
total = handshake {3} edges
