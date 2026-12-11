{-# OPTIONS --safe --without-K #-}
-- The block step behind the prime-power cyclotomic CRT.
--
-- Mahatab–Sampath, "Chinese Remainder Theorem for Cyclotomic Polynomials
-- in Z[X]", arXiv:1401.7696v3, Lemma 2.5 and block matrix (1.2): with
-- h = p^(e−1), split the coefficients of a residue modulo X^(p^e) − 1 into
-- p blocks x₀, …, x_{p−1} of length h. The CRT map sends them to
--
--   y   = A_h (x₀ + ⋯ + x_{p−1})          (lower cyclotomic factors)
--   b_i = x_i − x_{p−1},  i < p − 1        (the factor Φ_{p^e})
--
-- This module proves the change of variables that turns that map into
-- id ⊕ p·A_h, over any abelian group and any additive A. Its specialization
-- to the CRT map gives the diagonal equivalence of Theorem 2.6,
--   A_{p^e} ~ I_{(p−1)h} ⊕ p A_h,
-- once the block form above is established for that map (not done here).
--
-- Constructive counterpart of the paper's argument; the paper derives the
-- Smith form by the same block substitution.
open import Algebra.Bundles using (AbelianGroup)

module Algebra.PrimePowerBlock
  {a ℓa b ℓb} (G : AbelianGroup a ℓa) (H : AbelianGroup b ℓb) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; map; foldr′)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
import Relation.Binary.Reasoning.Setoid as Reasoning

module G = AbelianGroup G
module H = AbelianGroup H
open G using () renaming (Carrier to X; _∙_ to _+_; ε to 0g)
open H using () renaming (Carrier to Y; _∙_ to _⊕_; ε to 0h)

infix 8 -_ ⊖_
-_ : X → X
-_ = G._⁻¹

⊖_ : Y → Y
⊖_ = H._⁻¹

infixl 6 _-_
_-_ : X → X → X
x - y = x + - y

-- n·x in G and in H.
times : ℕ → X → X
times zero    x = 0g
times (suc n) x = x + times n x

timesH : ℕ → Y → Y
timesH zero    y = 0h
timesH (suc n) y = y ⊕ timesH n y

sum : ∀ {k} → Vec X k → X
sum = foldr′ _+_ 0g

-- Inputs: k free blocks and the last block z; there are p = k + 1 blocks.
-- Outputs: the k "top" blocks and the lower part y.
module Blocks (A : X → Y) (A-cong : ∀ {x y} → x G.≈ y → A x H.≈ A y)
         (A-+ : ∀ x y → A (x + y) H.≈ A x ⊕ A y) where

  -- The CRT block map of Lemma 2.5.
  crt : ∀ {k} → Vec X k × X → Vec X k × Y
  crt (xs , z) = map (_- z) xs , A (sum xs + z)

  -- Input change: x_i = b_i + z (inverse: b_i = x_i − z).
  shift : ∀ {k} → Vec X k × X → Vec X k × X
  shift (bs , z) = map (_+ z) bs , z

  -- Output change: y ↦ y − A(Σ b_i), on the image side.
  unshift : ∀ {k} → Vec X k × Y → Vec X k × Y
  unshift (bs , y) = bs , y ⊕ ⊖ A (sum bs)

  -- The diagonal map id ⊕ p·A, with p = k + 1.
  diagonal : ∀ {k} → Vec X k × X → Vec X k × Y
  diagonal {k} (bs , z) = bs , A (times (suc k) z)

  private
    module GR = Reasoning G.setoid
    module HR = Reasoning H.setoid

    -- (b + z) − z ≈ b
    plus-minus : ∀ b z → (b + z) - z G.≈ b
    plus-minus b z = GR.begin
      (b + z) - z   GR.≈⟨ G.assoc b z (- z) ⟩
      b + (z - z)   GR.≈⟨ G.∙-congˡ (G.inverseʳ z) ⟩
      b + 0g        GR.≈⟨ G.identityʳ b ⟩
      b             GR.∎

    -- Σ(b_i + z) + z ≈ Σ b_i + (k+1)·z
    sum-shift : ∀ {k} (bs : Vec X k) z →
      sum (map (_+ z) bs) + z G.≈ sum bs + times (suc k) z
    sum-shift [] z = GR.begin
      0g + z          GR.≈⟨ G.identityˡ z ⟩
      z               GR.≈⟨ G.sym (G.identityʳ z) ⟩
      z + 0g          GR.≈⟨ G.sym (G.identityˡ _) ⟩
      0g + (z + 0g)   GR.∎
    sum-shift {suc k} (b ∷ bs) z = GR.begin
      ((b + z) + S) + z               GR.≈⟨ G.assoc (b + z) S z ⟩
      (b + z) + (S + z)               GR.≈⟨ G.∙-congˡ (sum-shift bs z) ⟩
      (b + z) + (sum bs + T)          GR.≈⟨ G.assoc b z _ ⟩
      b + (z + (sum bs + T))          GR.≈⟨ G.∙-congˡ (G.sym (G.assoc z (sum bs) T)) ⟩
      b + ((z + sum bs) + T)          GR.≈⟨ G.∙-congˡ (G.∙-congʳ (G.comm z (sum bs))) ⟩
      b + ((sum bs + z) + T)          GR.≈⟨ G.∙-congˡ (G.assoc (sum bs) z T) ⟩
      b + (sum bs + (z + T))          GR.≈⟨ G.sym (G.assoc b (sum bs) _) ⟩
      (b + sum bs) + times (suc (suc k)) z GR.∎
      where S = sum (map (_+ z) bs); T = times (suc k) z

    -- (u ⊕ v) ⊕ ⊖ u ≈ v
    cancel-left : ∀ u v → (u ⊕ v) ⊕ ⊖ u H.≈ v
    cancel-left u v = HR.begin
      (u ⊕ v) ⊕ ⊖ u   HR.≈⟨ H.∙-congʳ (H.comm u v) ⟩
      (v ⊕ u) ⊕ ⊖ u   HR.≈⟨ H.assoc v u (⊖ u) ⟩
      v ⊕ (u ⊕ ⊖ u)   HR.≈⟨ H.∙-congˡ (H.inverseʳ u) ⟩
      v ⊕ 0h          HR.≈⟨ H.identityʳ v ⟩
      v               HR.∎

  -- Componentwise equality of block pairs.
  _≈B_ : ∀ {k} → Vec X k × Y → Vec X k × Y → Set _
  (bs , y) ≈B (cs , w) = Pointwise G._≈_ bs cs × y H.≈ w

  -- Main identity: unshift ∘ crt ∘ shift ≈ id ⊕ p·A  (Lemma 2.5).
  block-diagonal : ∀ {k} (u : Vec X k × X) →
    unshift (crt (shift u)) ≈B diagonal u
  block-diagonal {k} (bs , z) = tops bs , (HR.begin
      A (sum (map (_+ z) bs) + z) ⊕ ⊖ A (sum xs)
        HR.≈⟨ H.∙-congʳ (A-cong (sum-shift bs z)) ⟩
      A (sum bs + times (suc k) z) ⊕ ⊖ A (sum xs)
        HR.≈⟨ H.∙-cong (A-+ _ _) (H.⁻¹-cong (A-cong (sum-tops bs))) ⟩
      (A (sum bs) ⊕ A (times (suc k) z)) ⊕ ⊖ A (sum bs)
        HR.≈⟨ cancel-left _ _ ⟩
      A (times (suc k) z) HR.∎)
    where
    xs = map (_- z) (map (_+ z) bs)
    tops : ∀ {k} (bs : Vec X k) → Pointwise G._≈_ (map (_- z) (map (_+ z) bs)) bs
    tops []       = []
    tops (b ∷ bs) = plus-minus b z ∷ tops bs
    sum-tops : ∀ {k} (bs : Vec X k) → sum (map (_- z) (map (_+ z) bs)) G.≈ sum bs
    sum-tops []       = G.refl
    sum-tops (b ∷ bs) = G.∙-cong (plus-minus b z) (sum-tops bs)

  -- Inverses of the two changes of variables.
  unshift⁻¹ : ∀ {k} → Vec X k × Y → Vec X k × Y
  unshift⁻¹ (bs , y) = bs , y ⊕ A (sum bs)

  shift⁻¹ : ∀ {k} → Vec X k × X → Vec X k × X
  shift⁻¹ (xs , z) = map (_- z) xs , z

  _≈I_ : ∀ {k} → Vec X k × X → Vec X k × X → Set _
  (bs , y) ≈I (cs , w) = Pointwise G._≈_ bs cs × y G.≈ w

  private
    minus-plus : ∀ x z → (x - z) + z G.≈ x
    minus-plus x z = G.trans (G.assoc x (- z) z) (G.trans (G.∙-congˡ (G.inverseˡ z)) (G.identityʳ x))

    plus-minusH : ∀ y u → (y ⊕ u) ⊕ ⊖ u H.≈ y
    plus-minusH y u = H.trans (H.assoc y u (⊖ u)) (H.trans (H.∙-congˡ (H.inverseʳ u)) (H.identityʳ y))

    minus-plusH : ∀ y u → (y ⊕ ⊖ u) ⊕ u H.≈ y
    minus-plusH y u = H.trans (H.assoc y (⊖ u) u) (H.trans (H.∙-congˡ (H.inverseˡ u)) (H.identityʳ y))

  shift⁻¹-shift : ∀ {k} (u : Vec X k × X) → shift⁻¹ (shift u) ≈I u
  shift⁻¹-shift (bs , z) = go bs , G.refl
    where go : ∀ {k} (bs : Vec X k) → Pointwise G._≈_ (map (_- z) (map (_+ z) bs)) bs
          go [] = []
          go (b ∷ bs) = plus-minus b z ∷ go bs

  shift-shift⁻¹ : ∀ {k} (u : Vec X k × X) → shift (shift⁻¹ u) ≈I u
  shift-shift⁻¹ (xs , z) = go xs , G.refl
    where go : ∀ {k} (xs : Vec X k) → Pointwise G._≈_ (map (_+ z) (map (_- z) xs)) xs
          go [] = []
          go (x ∷ xs) = minus-plus x z ∷ go xs

  private
    pw-refl : ∀ {k} (bs : Vec X k) → Pointwise G._≈_ bs bs
    pw-refl [] = []
    pw-refl (b ∷ bs) = G.refl ∷ pw-refl bs

  unshift-unshift⁻¹ : ∀ {k} (v : Vec X k × Y) → unshift (unshift⁻¹ v) ≈B v
  unshift-unshift⁻¹ (bs , y) = pw-refl bs , plus-minusH y (A (sum bs))

  unshift⁻¹-unshift : ∀ {k} (v : Vec X k × Y) → unshift⁻¹ (unshift v) ≈B v
  unshift⁻¹-unshift (bs , y) = pw-refl bs , minus-plusH y (A (sum bs))

  -- A additive gives A(n·x) ≈ n·A(x): the diagonal block is p·A_h.
  A-times : A 0g H.≈ 0h → ∀ n x → A (times n x) H.≈ timesH n (A x)
  A-times A-0 zero    x = A-0
  A-times A-0 (suc n) x = H.trans (A-+ x _) (H.∙-congˡ (A-times A-0 n x))
