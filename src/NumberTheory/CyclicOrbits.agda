{-# OPTIONS --safe --without-K #-}
-- Orbits of translation by h on ℤ/n.
--
-- With d = gcd(n, h) and m = n/d, every x ∈ ℤ/n is a + j·h (mod n) for
-- exactly one a < d and j < m (`orbits`): the orbits of x ↦ x + h are the
-- d residue classes mod d, each a cycle of length m.
-- Injectivity: reducing mod d (d ∣ h, d ∣ n) recovers a; then
-- n ∣ (j′ − j)h gives m ∣ (j′ − j)·(h/d), and h/d is prime to m, so
-- j = j′. Surjectivity follows by counting (d·m = n,
-- `Counting.FinInjective`).
-- Source: ePrint 2025/2180, Section 4, Theorems 2–5 (finite permutation
--   generalization: the orbit partition behind the composite-length
--   overlap enumerator).
open import Data.Nat.Base using (ℕ; NonZero)
module NumberTheory.CyclicOrbits (n h : ℕ) .{{_ : NonZero n}} where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod
open import Data.Nat.Divisibility using (_∣_; divides; ∣m∸n∣n⇒∣m; *-cancelʳ-∣; n∣m*n; ∣m⇒∣m*n; ∣n⇒∣m*n; ∣-trans; ∣⇒≤)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0)
open import Data.Nat.Coprimality using (coprime-/gcd; coprime-divisor)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective; toℕ-fromℕ<)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)

d : ℕ
d = gcd n h

instance
  d-nonzero : NonZero d
  d-nonzero = ≢-nonZero (gcd[m,n]≢0 n h (inj₁ (≢-nonZero⁻¹ n)))

m h′ : ℕ
m = n / d
h′ = h / d

n-split : n ≡ m * d
n-split = sym (m/n*n≡m (gcd[m,n]∣m n h))

h-split : h ≡ h′ * d
h-split = sym (m/n*n≡m (gcd[m,n]∣n n h))

instance
  m-nonzero : NonZero m
  m-nonzero = ≢-nonZero (λ z → ≢-nonZero⁻¹ n (trans n-split (cong (_* d) z)))

-- The point a + j·h.
point : ℕ → ℕ → ℕ
point a j = (a + j * h) % n

private
  -- x mod n ≡ y mod n and x ≤ y give n ∣ y − x.
  same-residue : ∀ {x y} → x % n ≡ y % n → x ≤ y → n ∣ y ∸ x
  same-residue {x} {y} e x≤y = divides (y / n ∸ x / n) (begin
    y ∸ x                                 ≡⟨ cong₂ _∸_ (m≡m%n+[m/n]*n y n) (m≡m%n+[m/n]*n x n) ⟩
    (y % n + y / n * n) ∸ (x % n + x / n * n) ≡⟨ cong (λ r → (y % n + y / n * n) ∸ (r + x / n * n)) e ⟩
    (y % n + y / n * n) ∸ (y % n + x / n * n) ≡⟨ [m+n]∸[m+o]≡n∸o (y % n) _ _ ⟩
    y / n * n ∸ x / n * n                 ≡⟨ sym (*-distribʳ-∸ n (y / n) (x / n)) ⟩
    (y / n ∸ x / n) * n ∎)
    where open ≡-Reasoning

  -- (a + j·h) mod n mod d = a for a < d.
  first : ∀ a j → a < d → point a j % d ≡ a
  first a j a<d = trans (m∣n⇒o%n%m≡o%m d n (a + j * h) (gcd[m,n]∣m n h))
    (trans (%-remove-+ʳ a (∣n⇒∣m*n j (gcd[m,n]∣n n h))) (m<n⇒m%n≡m a<d))

  -- m ∣ k·h′ forces m ∣ k.
  coprime-step : ∀ k → n ∣ k * h → m ∣ k
  coprime-step k div = coprime-divisor (coprime-/gcd n h)
    (subst (m ∣_) (*-comm k h′) (*-cancelʳ-∣ d (subst₂ _∣_ n-split (trans (cong (k *_) h-split) (sym (*-assoc k h′ d))) div)))

  -- Same a: j ≤ j′ and equal points give j = j′.
  second : ∀ a j j′ → j < m → j′ < m → j ≤ j′ → point a j ≡ point a j′ → j ≡ j′
  second a j j′ j<m j′<m j≤j′ e = ≤-antisym j≤j′ (m∸n≡0⇒m≤n zero-gap)
    where
    gap-div : m ∣ j′ ∸ j
    gap-div = coprime-step (j′ ∸ j) (subst (n ∣_) (trans ([m+n]∸[m+o]≡n∸o a (j′ * h) (j * h)) (sym (*-distribʳ-∸ h j′ j)))
      (same-residue e (+-monoʳ-≤ a (*-monoˡ-≤ h j≤j′))))
    zero-gap : j′ ∸ j ≡ 0
    zero-gap with j′ ∸ j in eq
    ... | zero = refl
    ... | suc g = ⊥-elim (<-irrefl refl (≤-<-trans (∣⇒≤ (subst (m ∣_) eq gap-div)) (subst (_< m) eq (≤-<-trans (m∸n≤m j′ j) j′<m))))
      where open import Data.Empty using (⊥-elim)

point-injective : ∀ a a′ j j′ → a < d → a′ < d → j < m → j′ < m → point a j ≡ point a′ j′ → a ≡ a′ × j ≡ j′
point-injective a a′ j j′ a<d a′<d j<m j′<m e = same-a , same-j
  where
  same-a : a ≡ a′
  same-a = trans (sym (first a j a<d)) (trans (cong (_% d) e) (first a′ j′ a′<d))
  same-j : j ≡ j′
  same-j with ≤-total j j′
  ... | inj₁ j≤j′ = second a j j′ j<m j′<m j≤j′ (trans e (cong (λ x → point x j′) (sym same-a)))
  ... | inj₂ j′≤j = sym (second a j′ j j′<m j<m j′≤j (sym (trans e (cong (λ x → point x j′) (sym same-a)))))

------------------------------------------------------------------------
-- The orbit bijection

open import Data.Fin.Base using (combine; remQuot; cast)
open import Data.Fin.Properties using (*↔×; remQuot-combine; combine-remQuot; toℕ-cast; cast-involutive)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Counting.FinInjective using (bijection)

private
  size : d * m ≡ n
  size = trans (*-comm d m) (sym n-split)

  pair : Fin n → Fin d × Fin m
  pair i = remQuot {d} m (cast (sym size) i)

  F : Fin n → Fin n
  F i = fromℕ< (m%n<n (toℕ (proj₁ (pair i)) + toℕ (proj₂ (pair i)) * h) n)

  F-injective : ∀ {i i′} → F i ≡ F i′ → i ≡ i′
  F-injective {i} {i′} e with point-injective _ _ _ _ (toℕ<n (proj₁ (pair i))) (toℕ<n (proj₁ (pair i′))) (toℕ<n (proj₂ (pair i))) (toℕ<n (proj₂ (pair i′)))
    (trans (sym (toℕ-fromℕ< _)) (trans (cong toℕ e) (toℕ-fromℕ< _)))
  ... | (ea , ej) = trans (sym (cast-back i)) (trans (cong (cast size) (trans (sym (combine-remQuot {d} m _)) (trans (cong₂ combine (toℕ-injective ea) (toℕ-injective ej)) (combine-remQuot {d} m _)))) (cast-back i′))
    where
    cast-back : ∀ x → cast size (cast (sym size) x) ≡ x
    cast-back x = toℕ-injective (trans (toℕ-cast size (cast (sym size) x)) (toℕ-cast (sym size) x))

-- Fin d × Fin m ≅ ℤ/n, (a, j) ↦ a + j·h mod n.
orbits : (Fin d × Fin m) ↔ Fin n
orbits = ↔-trans (↔-sym (*↔× {d} {m})) (↔-trans castIso (bijection F F-injective))
  where
  castIso : Fin (d * m) ↔ Fin n
  castIso = mk↔ₛ′ (cast size) (cast (sym size)) (λ x → toℕ-injective (trans (toℕ-cast size (cast (sym size) x)) (toℕ-cast (sym size) x))) (λ x → toℕ-injective (trans (toℕ-cast (sym size) (cast size x)) (toℕ-cast size x)))

orbits-value : ∀ a j → toℕ (Inverse.to orbits (a , j)) ≡ point (toℕ a) (toℕ j)
orbits-value a j = trans (toℕ-fromℕ< _) (cong (λ p → point (toℕ (proj₁ p)) (toℕ (proj₂ p)))
  (trans (cong (remQuot {d} m) (toℕ-injective (trans (toℕ-cast (sym size) (cast size (combine a j))) (toℕ-cast size (combine a j))))) (remQuot-combine a j)))
