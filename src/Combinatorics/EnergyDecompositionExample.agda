{-# OPTIONS --safe --without-K #-}
-- ℤ/5 with S = {0, 1, 2} (w = 3): the only 3-term progression is 0, 1, 2
-- with middle 1, so M = 2 (x, y = 0, 2 or 2, 0) and D = 0; hence
-- E = 2·9 − 3 + 2·2 = 19 (`energy-value`, `counts`); A = 1 (`half`).
-- For S′ = {0, 1, 2, 3}: Q = 1 and D = 8Q = 8 (`one-pairing`, `eight`).
module Combinatorics.EnergyDecompositionExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

_⊕_ : Fin 5 → Fin 5 → Fin 5
0F ⊕ 0F = 0F
0F ⊕ 1F = 1F
0F ⊕ 2F = 2F
0F ⊕ 3F = 3F
0F ⊕ 4F = 4F
1F ⊕ 0F = 1F
1F ⊕ 1F = 2F
1F ⊕ 2F = 3F
1F ⊕ 3F = 4F
1F ⊕ 4F = 0F
2F ⊕ 0F = 2F
2F ⊕ 1F = 3F
2F ⊕ 2F = 4F
2F ⊕ 3F = 0F
2F ⊕ 4F = 1F
3F ⊕ 0F = 3F
3F ⊕ 1F = 4F
3F ⊕ 2F = 0F
3F ⊕ 3F = 1F
3F ⊕ 4F = 2F
4F ⊕ 0F = 4F
4F ⊕ 1F = 0F
4F ⊕ 2F = 1F
4F ⊕ 3F = 2F
4F ⊕ 4F = 3F

comm : ∀ a b → a ⊕ b ≡ b ⊕ a
comm 0F 0F = refl
comm 0F 1F = refl
comm 0F 2F = refl
comm 0F 3F = refl
comm 0F 4F = refl
comm 1F 0F = refl
comm 1F 1F = refl
comm 1F 2F = refl
comm 1F 3F = refl
comm 1F 4F = refl
comm 2F 0F = refl
comm 2F 1F = refl
comm 2F 2F = refl
comm 2F 3F = refl
comm 2F 4F = refl
comm 3F 0F = refl
comm 3F 1F = refl
comm 3F 2F = refl
comm 3F 3F = refl
comm 3F 4F = refl
comm 4F 0F = refl
comm 4F 1F = refl
comm 4F 2F = refl
comm 4F 3F = refl
comm 4F 4F = refl

cancel : ∀ a b d → a ⊕ b ≡ a ⊕ d → b ≡ d
cancel 0F 0F 0F _ = refl
cancel 0F 0F 1F ()
cancel 0F 0F 2F ()
cancel 0F 0F 3F ()
cancel 0F 0F 4F ()
cancel 0F 1F 0F ()
cancel 0F 1F 1F _ = refl
cancel 0F 1F 2F ()
cancel 0F 1F 3F ()
cancel 0F 1F 4F ()
cancel 0F 2F 0F ()
cancel 0F 2F 1F ()
cancel 0F 2F 2F _ = refl
cancel 0F 2F 3F ()
cancel 0F 2F 4F ()
cancel 0F 3F 0F ()
cancel 0F 3F 1F ()
cancel 0F 3F 2F ()
cancel 0F 3F 3F _ = refl
cancel 0F 3F 4F ()
cancel 0F 4F 0F ()
cancel 0F 4F 1F ()
cancel 0F 4F 2F ()
cancel 0F 4F 3F ()
cancel 0F 4F 4F _ = refl
cancel 1F 0F 0F _ = refl
cancel 1F 0F 1F ()
cancel 1F 0F 2F ()
cancel 1F 0F 3F ()
cancel 1F 0F 4F ()
cancel 1F 1F 0F ()
cancel 1F 1F 1F _ = refl
cancel 1F 1F 2F ()
cancel 1F 1F 3F ()
cancel 1F 1F 4F ()
cancel 1F 2F 0F ()
cancel 1F 2F 1F ()
cancel 1F 2F 2F _ = refl
cancel 1F 2F 3F ()
cancel 1F 2F 4F ()
cancel 1F 3F 0F ()
cancel 1F 3F 1F ()
cancel 1F 3F 2F ()
cancel 1F 3F 3F _ = refl
cancel 1F 3F 4F ()
cancel 1F 4F 0F ()
cancel 1F 4F 1F ()
cancel 1F 4F 2F ()
cancel 1F 4F 3F ()
cancel 1F 4F 4F _ = refl
cancel 2F 0F 0F _ = refl
cancel 2F 0F 1F ()
cancel 2F 0F 2F ()
cancel 2F 0F 3F ()
cancel 2F 0F 4F ()
cancel 2F 1F 0F ()
cancel 2F 1F 1F _ = refl
cancel 2F 1F 2F ()
cancel 2F 1F 3F ()
cancel 2F 1F 4F ()
cancel 2F 2F 0F ()
cancel 2F 2F 1F ()
cancel 2F 2F 2F _ = refl
cancel 2F 2F 3F ()
cancel 2F 2F 4F ()
cancel 2F 3F 0F ()
cancel 2F 3F 1F ()
cancel 2F 3F 2F ()
cancel 2F 3F 3F _ = refl
cancel 2F 3F 4F ()
cancel 2F 4F 0F ()
cancel 2F 4F 1F ()
cancel 2F 4F 2F ()
cancel 2F 4F 3F ()
cancel 2F 4F 4F _ = refl
cancel 3F 0F 0F _ = refl
cancel 3F 0F 1F ()
cancel 3F 0F 2F ()
cancel 3F 0F 3F ()
cancel 3F 0F 4F ()
cancel 3F 1F 0F ()
cancel 3F 1F 1F _ = refl
cancel 3F 1F 2F ()
cancel 3F 1F 3F ()
cancel 3F 1F 4F ()
cancel 3F 2F 0F ()
cancel 3F 2F 1F ()
cancel 3F 2F 2F _ = refl
cancel 3F 2F 3F ()
cancel 3F 2F 4F ()
cancel 3F 3F 0F ()
cancel 3F 3F 1F ()
cancel 3F 3F 2F ()
cancel 3F 3F 3F _ = refl
cancel 3F 3F 4F ()
cancel 3F 4F 0F ()
cancel 3F 4F 1F ()
cancel 3F 4F 2F ()
cancel 3F 4F 3F ()
cancel 3F 4F 4F _ = refl
cancel 4F 0F 0F _ = refl
cancel 4F 0F 1F ()
cancel 4F 0F 2F ()
cancel 4F 0F 3F ()
cancel 4F 0F 4F ()
cancel 4F 1F 0F ()
cancel 4F 1F 1F _ = refl
cancel 4F 1F 2F ()
cancel 4F 1F 3F ()
cancel 4F 1F 4F ()
cancel 4F 2F 0F ()
cancel 4F 2F 1F ()
cancel 4F 2F 2F _ = refl
cancel 4F 2F 3F ()
cancel 4F 2F 4F ()
cancel 4F 3F 0F ()
cancel 4F 3F 1F ()
cancel 4F 3F 2F ()
cancel 4F 3F 3F _ = refl
cancel 4F 3F 4F ()
cancel 4F 4F 0F ()
cancel 4F 4F 1F ()
cancel 4F 4F 2F ()
cancel 4F 4F 3F ()
cancel 4F 4F 4F _ = refl

halve : ∀ a c → a ⊕ a ≡ c ⊕ c → a ≡ c
halve 0F 0F _ = refl
halve 0F 1F ()
halve 0F 2F ()
halve 0F 3F ()
halve 0F 4F ()
halve 1F 0F ()
halve 1F 1F _ = refl
halve 1F 2F ()
halve 1F 3F ()
halve 1F 4F ()
halve 2F 0F ()
halve 2F 1F ()
halve 2F 2F _ = refl
halve 2F 3F ()
halve 2F 4F ()
halve 3F 0F ()
halve 3F 1F ()
halve 3F 2F ()
halve 3F 3F _ = refl
halve 3F 4F ()
halve 4F 0F ()
halve 4F 1F ()
halve 4F 2F ()
halve 4F 3F ()
halve 4F 4F _ = refl

S : Fin 5 → Bool
S 0F = true
S 1F = true
S 2F = true
S _ = false

open import Combinatorics.EnergyDecomposition _⊕_ comm cancel halve S
import Combinatorics.EnergyDecomposition

energy-value : energy ≡ 19
energy-value = refl

counts : centred ≡ 2
counts = refl

none : distinct ≡ 0
none = refl

half : progressions-half ≡ 1
half = refl

-- S′ = {0, 1, 2, 3}: the pairing 0 + 3 = 1 + 2 is the only one, so Q = 1, D = 8.
S′ : Fin 5 → Bool
S′ 4F = false
S′ _ = true

module Four = Combinatorics.EnergyDecomposition _⊕_ comm cancel halve S′

one-pairing : Four.quadruples-canonical ≡ 1
one-pairing = refl

eight : Four.distinct ≡ 8
eight = refl
