{-# OPTIONS --safe --without-K #-}
-- Reed–Muller codes as evaluation codes.
--
-- A multilinear Boolean polynomial in m + 1 variables is a pair (g, h)
-- standing for g + x·h, with g, h in the remaining m variables (`Poly`).
-- Its value table lists the points with x = 0 first (`points`, `table`).
-- `DegLt n p` says every monomial of p has fewer than n variables, so
-- DegLt (r + 1) is total degree ≤ r. Then
--   RM r m = {table p : deg p ≤ r}           (`sound`, `complete`),
-- the classical definition of RM(r, m) by evaluation of Boolean
-- polynomials of degree ≤ r. The key identity is
--   table (g + x·h) = table g ++ (table g ⊕ table h)          (`table-pair`),
-- the Plotkin (u | u + v) step.
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes,
-- Ch. 13 §3 (definition by Boolean functions, Theorem 2 for (u | u + v)).
module Codes.ReedMullerEvaluation where

open import Data.Bool.Base using (Bool; true; false; _xor_; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; pred)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; zipWith; replicate)
open import Data.Vec.Properties using (map-++; map-∘)
open import Relation.Binary.PropositionalEquality
open import Bits.Xor using (Bits; _⊕_; zeros; ⊕-identityʳ)
open import Codes.ReedMuller using (L; ones; RM; repetition-zero; repetition-ones; full; plotkin)

Poly : ℕ → Set
Poly zero = Bool
Poly (suc m) = Poly m × Poly m

evaluate : ∀ {m} → Poly m → Vec Bool m → Bool
evaluate {zero} c [] = c
evaluate {suc m} (g , h) (x ∷ xs) = evaluate g xs xor (x ∧ evaluate h xs)

points : ∀ m → Vec (Vec Bool m) (L m)
points zero = [] ∷ []
points (suc m) = map (false ∷_) (points m) ++ map (true ∷_) (points m)

table : ∀ {m} → Poly m → Bits (L m)
table {m} p = map (evaluate p) (points m)

-- Every monomial has fewer than n variables.
DegLt : ℕ → ∀ {m} → Poly m → Set
DegLt n {suc m} (g , h) = DegLt n g × DegLt (pred n) h
DegLt n {zero} c = Constant n c
  where
  Constant : ℕ → Bool → Set
  Constant zero c = c ≡ false
  Constant (suc _) _ = ⊤

private
  xor-false : ∀ b → b xor false ≡ b
  xor-false true = refl
  xor-false false = refl

  zipWith-map : ∀ {A : Set} {k} (f g : A → Bool) (xs : Vec A k) →
    zipWith _xor_ (map f xs) (map g xs) ≡ map (λ x → f x xor g x) xs
  zipWith-map f g [] = refl
  zipWith-map f g (x ∷ xs) = cong (_ ∷_) (zipWith-map f g xs)

  map-cong : ∀ {A : Set} {k} {f g : A → Bool} → (∀ x → f x ≡ g x) → (xs : Vec A k) → map f xs ≡ map g xs
  map-cong e [] = refl
  map-cong e (x ∷ xs) = cong₂ _∷_ (e x) (map-cong e xs)

  replicate-++ : ∀ a b (x : Bool) → replicate (a Data.Nat.Base.+ b) x ≡ replicate a x ++ replicate b x
  replicate-++ zero b x = refl
  replicate-++ (suc a) b x = cong (x ∷_) (replicate-++ a b x)

  zeros-++ : ∀ a b → zeros {a Data.Nat.Base.+ b} ≡ zeros {a} ++ zeros {b}
  zeros-++ zero b = refl
  zeros-++ (suc a) b = cong (false ∷_) (zeros-++ a b)

table-pair : ∀ {m} (g h : Poly m) → table {suc m} (g , h) ≡ table g ++ (table g ⊕ table h)
table-pair {m} g h = begin
  map (evaluate (g , h)) (map (false ∷_) P ++ map (true ∷_) P)
    ≡⟨ map-++ (evaluate (g , h)) (map (false ∷_) P) _ ⟩
  map (evaluate (g , h)) (map (false ∷_) P) ++ map (evaluate (g , h)) (map (true ∷_) P)
    ≡⟨ cong₂ _++_ (trans (sym (map-∘ _ _ P)) (map-cong (λ x → xor-false (evaluate g x)) P))
                  (trans (sym (map-∘ _ _ P)) (sym (zipWith-map (evaluate g) (evaluate h) P))) ⟩
  table g ++ (table g ⊕ table h) ∎
  where
  open ≡-Reasoning
  P = points m

------------------------------------------------------------------------
-- Constants

zero-poly : ∀ m → Poly m
zero-poly zero = false
zero-poly (suc m) = zero-poly m , zero-poly m

one-poly : ∀ m → Poly m
one-poly zero = true
one-poly (suc m) = one-poly m , zero-poly m

zero-deg : ∀ n m → DegLt n (zero-poly m)
zero-deg zero zero = refl
zero-deg (suc n) zero = tt
zero-deg n (suc m) = zero-deg n m , zero-deg (pred n) m

one-deg : ∀ m → DegLt 1 (one-poly m)
one-deg zero = tt
one-deg (suc m) = one-deg m , zero-deg 0 m

-- Degree < 0: the zero polynomial, whose table is 0.
table-zero : ∀ {m} (p : Poly m) → DegLt 0 p → table p ≡ zeros
table-zero {zero} p refl = refl
table-zero {suc m} (g , h) (dg , dh) = trans (table-pair {m} g h)
  (trans (cong₂ (λ u v → u ++ (u ⊕ v)) (table-zero {m} g dg) (table-zero {m} h dh))
    (trans (cong (zeros {L m} ++_) (⊕-identityʳ (zeros {L m}))) (sym (zeros-++ (L m) (L m)))))

-- Degree ≤ 0: constant tables.
table-constant : ∀ {m} (p : Poly m) → DegLt 1 p → table p ≡ zeros ⊎ table p ≡ ones
table-constant {zero} false _ = inj₁ refl
table-constant {zero} true _ = inj₂ refl
table-constant {suc m} (g , h) (dg , dh) with table-constant {m} g dg
... | inj₁ e = inj₁ (trans (table-pair {m} g h) (trans (cong₂ (λ u v → u ++ (u ⊕ v)) e (table-zero {m} h dh))
      (trans (cong (zeros {L m} ++_) (⊕-identityʳ (zeros {L m}))) (sym (zeros-++ (L m) (L m))))))
... | inj₂ e = inj₂ (trans (table-pair {m} g h) (trans (cong₂ (λ u v → u ++ (u ⊕ v)) e (table-zero {m} h dh))
      (trans (cong (ones {L m} ++_) (⊕-identityʳ (ones {L m}))) (sym (replicate-++ (L m) (L m) true)))))

table-zero-poly : ∀ m → table (zero-poly m) ≡ zeros
table-zero-poly m = table-zero (zero-poly m) (zero-deg 0 m)

table-one-poly : ∀ m → table (one-poly m) ≡ ones
table-one-poly zero = refl
table-one-poly (suc m) = trans (table-pair (one-poly m) (zero-poly m))
  (trans (cong₂ (λ u v → u ++ (u ⊕ v)) (table-one-poly m) (table-zero-poly m))
    (trans (cong (ones {L m} ++_) (⊕-identityʳ (ones {L m}))) (sym (replicate-++ (L m) (L m) true))))

------------------------------------------------------------------------
-- The equivalence

complete : ∀ r {m} (p : Poly m) → DegLt (suc r) p → RM r m (table p)
complete zero p d with table-constant p d
... | inj₁ e = subst (RM 0 _) (sym e) repetition-zero
... | inj₂ e = subst (RM 0 _) (sym e) repetition-ones
complete (suc r) {zero} c _ = full (c ∷ [])
complete (suc r) {suc m} (g , h) (dg , dh) =
  subst (RM (suc r) (suc m)) (sym (table-pair {m} g h)) (plotkin (complete (suc r) {m} g dg) (complete r {m} h dh))

sound : ∀ {r m c} → RM r m c → ∃ λ p → DegLt (suc r) p × table p ≡ c
sound {m = m} repetition-zero = zero-poly m , zero-deg 1 m , table-zero-poly m
sound {m = m} repetition-ones = one-poly m , one-deg m , table-one-poly m
sound (full (c ∷ [])) = c , tt , refl
sound (plotkin {m = m} u v) with sound u | sound v
... | g , dg , eg | h , dh , eh = (g , h) , (dg , dh) , trans (table-pair {m} g h) (cong₂ (λ a b → a ++ (a ⊕ b)) eg eh)
