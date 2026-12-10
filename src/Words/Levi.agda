{-# OPTIONS --safe --without-K #-}
-- Levi's lemma and commuting words.
--
-- Levi's lemma: if x y = u v in a free monoid, then one of x, u is a
-- prefix of the other and the overlap t is shared:
--   u = x t and y = t v,   or   x = u t and v = t y      (`levi`).
-- Consequence (Lyndon–Schützenberger): x y = y x exactly when x and y are
-- powers of a common word z (`commute→powers`, `powers→commute`).
-- The proof of `commute→powers` is the Euclidean algorithm on lengths:
-- if |x| ≤ |y| then y = x w with x w = w x, and |x| + |w| < |x| + |y|
-- unless x is empty.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/Combinatorics/Words/LeviDefectPeriod.lean,
--   `List.levi_append_eq_append_iff`,
--   `List.leviLemma_commutingWords_commonRootPower` (direct ports).
-- Reference: M. Lothaire, Combinatorics on Words, Cambridge University
-- Press (1997), Proposition 1.3.2 and Proposition 1.3.1; F. W. Levi,
-- "On semigroups", Bull. Calcutta Math. Soc. 36 (1944), 141–146.
module Words.Levi {a} {A : Set a} where

open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective; length-++)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-comm; +-suc; ≤-refl; m≤n+m)
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality

levi : ∀ (x y u v : List A) → x ++ y ≡ u ++ v →
  (∃ λ t → u ≡ x ++ t × y ≡ t ++ v) ⊎ (∃ λ t → x ≡ u ++ t × v ≡ t ++ y)
levi [] y u v e = inj₁ (u , refl , e)
levi (c ∷ x) y [] v e = inj₂ (c ∷ x , refl , sym e)
levi (c ∷ x) y (d ∷ u) v e with ∷-injective e
... | refl , e′ with levi x y u v e′
...   | inj₁ (t , p , q) = inj₁ (t , cong (c ∷_) p , q)
...   | inj₂ (t , p , q) = inj₂ (t , cong (c ∷_) p , q)

-- Word powers.
_^_ : List A → ℕ → List A
z ^ zero = []
z ^ suc k = z ++ z ^ k

^-+ : ∀ z m n → z ^ (m + n) ≡ z ^ m ++ z ^ n
^-+ z zero n = refl
^-+ z (suc m) n = trans (cong (z ++_) (^-+ z m n)) (sym (++-assoc z (z ^ m) (z ^ n)))

powers→commute : ∀ z m n → z ^ m ++ z ^ n ≡ z ^ n ++ z ^ m
powers→commute z m n = trans (sym (^-+ z m n)) (trans (cong (z ^_) (+-comm m n)) (^-+ z n m))

Powers : List A → List A → Set a
Powers x y = ∃ λ z → ∃₂ λ m n → x ≡ z ^ m × y ≡ z ^ n

private
  swap : ∀ {x y} → Powers x y → Powers y x
  swap (z , m , n , p , q) = z , n , m , q , p

  -- If x w = w x is witnessed by z, then x (x w) has the same root.
  extend : ∀ {x w} → Powers x w → Powers x (x ++ w)
  extend {x} {w} (z , m , n , refl , refl) = z , m , m + n , refl , sym (^-+ z m n)

  cancelˡ : ∀ (x : List A) {p q} → x ++ p ≡ x ++ q → p ≡ q
  cancelˡ [] e = e
  cancelˡ (c ∷ x) e = cancelˡ x (proj₂ (∷-injective e))

  -- If q = p w and p q = q p, then p w = w p.
  reduce : ∀ (p : List A) {q} w → q ≡ p ++ w → p ++ q ≡ q ++ p → p ++ w ≡ w ++ p
  reduce p {q} w q≡pw e = cancelˡ p (begin
    p ++ (p ++ w)     ≡⟨ cong (p ++_) (sym q≡pw) ⟩
    p ++ q            ≡⟨ e ⟩
    q ++ p            ≡⟨ cong (_++ p) q≡pw ⟩
    (p ++ w) ++ p     ≡⟨ ++-assoc p w p ⟩
    p ++ (w ++ p)     ∎)
    where open ≡-Reasoning

  -- |p| + |w| = |q| ≤ |r| + |q| when q = p w.
  shorter : ∀ (p : List A) {q} (w r : List A) → q ≡ p ++ w → length p + length w ≤ length r + length q
  shorter p w r refl = ≤-trans (≤-reflexive (sym (length-++ p {w}))) (m≤n+m _ (length r))

  flip : ∀ m n → n + suc m ≡ m + suc n
  flip m n = trans (+-suc n m) (trans (cong suc (+-comm n m)) (sym (+-suc m n)))

  -- Fuel bounds |x| + |y|.
  go : ∀ n (x y : List A) → length x + length y ≤ n → x ++ y ≡ y ++ x → Powers x y
  go n [] y _ _ = y , 0 , 1 , refl , sym (++-identityʳ y)
  go n (c ∷ x) [] _ _ = c ∷ x , 1 , 0 , sym (++-identityʳ (c ∷ x)) , refl
  go (suc n) (c ∷ x) (d ∷ y) (s≤s bound) e with levi (c ∷ x) (d ∷ y) (d ∷ y) (c ∷ x) e
  ... | inj₁ (w , y≡xw , _) =
    subst (Powers (c ∷ x)) (sym y≡xw)
      (extend (go n (c ∷ x) w
        (≤-trans (shorter (c ∷ x) w x y≡xw) bound)
        (reduce (c ∷ x) w y≡xw e)))
  ... | inj₂ (w , x≡yw , _) =
    subst (λ x′ → Powers x′ (d ∷ y)) (sym x≡yw)
      (swap (extend (go n (d ∷ y) w
        (≤-trans (shorter (d ∷ y) w y x≡yw) (≤-trans (≤-reflexive (flip (length x) (length y))) bound))
        (reduce (d ∷ y) w x≡yw (sym e)))))

commute→powers : ∀ x y → x ++ y ≡ y ++ x → Powers x y
commute→powers x y = go (length x + length y) x y ≤-refl
