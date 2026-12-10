{-# OPTIONS --safe --without-K #-}
-- Beaver multiplication triples over a commutative ring.
--
-- Parties hold additive shares of x, y and of a precomputed triple
-- (a, b, c) with c = ab. They open d = x - a and e = y - b, then each
-- party i computes zᵢ = cᵢ + d·bᵢ + e·aᵢ, and one party adds d·e.
-- Results:
--   * correctness on values: xy = c + d·b + e·a + d·e (`beaver`);
--   * correctness on shares: the zᵢ sum to xy (`beaver-shares`);
--   * privacy of the opening: for fixed (x, y) the map
--     (a, b) ↦ (x - a, y - b) is its own inverse (`open-involutive`), so a
--     uniform mask (a, b) makes the opened (d, e) uniform whatever x and y
--     are. The probability statement itself is not formalized.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/CodedComputing/PolynomialMasking.lean,
--   `hasLaw_uniformOn_beaverOpen`, `indepFun_beaverOpen`
--   (constructive counterpart: the bijection behind the uniform law; the
--   multiplication identity is added from the reference).
-- Reference: D. Beaver, "Efficient multiparty protocols using circuit
-- randomization", CRYPTO 1991, LNCS 576, 420–432.
open import Algebra.Bundles using (CommutativeRing)
module Secret.Beaver {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; []; _∷_; foldr)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; con)
open import Data.Integer.Base using (+_)

beaver : ∀ x y a b c → c ≈ a * b → x * y ≈ c + (x - a) * b + (y - b) * a + (x - a) * (y - b)
beaver x y a b c e = begin
  x * y                                                ≈⟨ solve 4 (λ x y a b → x :* y :=
                                                          a :* b :+ (x :- a) :* b :+ (y :- b) :* a :+ (x :- a) :* (y :- b)) refl x y a b ⟩
  a * b + (x - a) * b + (y - b) * a + (x - a) * (y - b) ≈⟨ +-congʳ (+-congʳ (+-congʳ (sym e))) ⟩
  c + (x - a) * b + (y - b) * a + (x - a) * (y - b)     ∎

------------------------------------------------------------------------
-- Additive shares

sum : ∀ {n} → Vec Carrier n → Carrier
sum = foldr _ _+_ 0#

-- Local step of each party after opening d and e.
local : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
local d e aᵢ bᵢ cᵢ = cᵢ + d * bᵢ + e * aᵢ

locals : ∀ {n} → Carrier → Carrier → Vec Carrier n → Vec Carrier n → Vec Carrier n → Vec Carrier n
locals d e [] [] [] = []
locals d e (a ∷ as) (b ∷ bs) (c ∷ cs) = local d e a b c ∷ locals d e as bs cs

-- Party 0 also adds d·e.
outputs : ∀ {n} → Carrier → Carrier → Vec Carrier (suc n) → Vec Carrier (suc n) → Vec Carrier (suc n) → Vec Carrier (suc n)
outputs d e (a ∷ as) (b ∷ bs) (c ∷ cs) = (local d e a b c + d * e) ∷ locals d e as bs cs

locals-sum : ∀ {n} d e (as bs cs : Vec Carrier n) →
  sum (locals d e as bs cs) ≈ sum cs + d * sum bs + e * sum as
locals-sum d e [] [] [] = solve 2 (λ d e → :0 := :0 :+ d :* :0 :+ e :* :0) refl d e
  where :0 = con (+ 0)
locals-sum d e (a ∷ as) (b ∷ bs) (c ∷ cs) = begin
  local d e a b c + sum (locals d e as bs cs)               ≈⟨ +-congˡ (locals-sum d e as bs cs) ⟩
  (c + d * b + e * a) + (sum cs + d * sum bs + e * sum as)  ≈⟨ solve 8 (λ d e a b c u v w →
      (c :+ d :* b :+ e :* a) :+ (u :+ d :* v :+ e :* w) := (c :+ u) :+ d :* (b :+ v) :+ e :* (a :+ w))
      refl d e a b c (sum cs) (sum bs) (sum as) ⟩
  (c + sum cs) + d * (b + sum bs) + e * (a + sum as)        ∎

-- The output shares sum to xy.
beaver-shares : ∀ {n} x y (as bs cs : Vec Carrier (suc n)) → sum cs ≈ sum as * sum bs →
  sum (outputs (x - sum as) (y - sum bs) as bs cs) ≈ x * y
beaver-shares x y (a ∷ as) (b ∷ bs) (c ∷ cs) triple = begin
  (local d e a b c + d * e) + sum (locals d e as bs cs)          ≈⟨ +-congˡ (locals-sum d e as bs cs) ⟩
  ((c + d * b + e * a) + d * e) + (sum cs + d * sum bs + e * sum as) ≈⟨ solve 9 (λ d e a b c u v w z →
      ((c :+ d :* b :+ e :* a) :+ d :* e) :+ (u :+ d :* v :+ e :* w)
      := (c :+ u) :+ d :* (b :+ v) :+ e :* (a :+ w) :+ d :* e)
      refl d e a b c (sum cs) (sum bs) (sum as) x ⟩
  sum (c ∷ cs) + d * B + e * A + d * e                           ≈⟨ sym (beaver x y A B (sum (c ∷ cs)) triple) ⟩
  x * y                                                          ∎
  where
  A = a + sum as
  B = b + sum bs
  d = x - A
  e = y - B

------------------------------------------------------------------------
-- The opening is a bijection of the mask

open-mask : Carrier → Carrier → Carrier × Carrier → Carrier × Carrier
open-mask x y (a , b) = x - a , y - b

private
  sub-sub : ∀ x a → x - (x - a) ≈ a
  sub-sub x a = solve 2 (λ x a → x :- (x :- a) := a) refl x a

-- Opening twice gives back the mask: the map is its own inverse.
open-involutive : ∀ x y a b →
  let (a′ , b′) = open-mask x y (open-mask x y (a , b)) in a′ ≈ a × b′ ≈ b
open-involutive x y a b = sub-sub x a , sub-sub y b
