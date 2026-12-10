{-# OPTIONS --safe --without-K #-}
-- Divisibility budgets for matrix products.
--
-- Over a commutative ring write d ∣ x when x ≈ q·d for some q. If every
-- entry Aᵢⱼ is divisible by p^αᵢⱼ and every Bⱼₖ by p^βⱼₖ, then (AB)ᵢₖ is
-- divisible by p^μ for every μ ≤ αᵢⱼ + βⱼₖ (all j) (`product-budget`); in
-- particular by p^(minⱼ(αᵢⱼ + βⱼₖ)). An empty inner dimension gives the
-- zero entry, divisible by everything. Uniform gains add under
-- composition (`uniform-budget`): p^g ∣ A and p^h ∣ B entrywise give
-- p^(g+h) ∣ AB. No p-adic numbers are needed.
-- Provenance: constructive finite counterpart of the divisibility
--   bookkeeping `main_ind`, `divisor_into_dual_shift` of the original RH
--   proof (as described in the rh-lean-roadmap reading guide); a general
--   matrix lemma, not a port of those results.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.DivisibilityBudget {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (m+[n∸m]≡n)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Definitions.RawSemiring (Algebra.Bundles.Semiring.rawSemiring semiring) public using (_^_)
import Algebra.Bundles
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Matrix.Base semiring using (Matrix; _·_)
open import Level using (_⊔_)

infix 4 _∣_
_∣_ : Carrier → Carrier → Set (c ⊔ ℓ)
d ∣ x = Σ Carrier (λ q → x ≈ q * d)

∣-sum : ∀ {n} {d} (f : Fin n → Carrier) → (∀ i → d ∣ f i) → d ∣ sum f
∣-sum {ℕ.zero} {d} f h = 0# , sym (zeroˡ d)
∣-sum {ℕ.suc n} {d} f h with h zero | ∣-sum (λ i → f (suc i)) (λ i → h (suc i))
... | q , e | r , e′ = q + r , trans (+-cong e e′) (sym (distribʳ d q r))

∣-* : ∀ {a b x y} → a ∣ x → b ∣ y → a * b ∣ x * y
∣-* {a} {b} (q , e) (r , e′) = q * r , trans (*-cong e e′)
  (trans (*-assoc q a (r * b)) (trans (*-congˡ (trans (sym (*-assoc a r b)) (trans (*-congʳ (*-comm a r)) (*-assoc r a b))))
    (sym (*-assoc q r (a * b)))))

∣-trans : ∀ {a b x} → a ∣ b → b ∣ x → a ∣ x
∣-trans {a} {b} (q , e) (r , e′) = r * q , trans e′ (trans (*-congˡ e) (sym (*-assoc r q a)))

^-+ : ∀ p m n → p ^ (m ℕ.+ n) ≈ p ^ m * p ^ n
^-+ p ℕ.zero n = sym (*-identityˡ _)
^-+ p (ℕ.suc m) n = trans (*-congˡ (^-+ p m n)) (sym (*-assoc p (p ^ m) (p ^ n)))

-- Smaller powers divide larger ones.
^-∣ : ∀ p {m e} → m ≤ e → p ^ m ∣ p ^ e
^-∣ p {m} {e} m≤e = p ^ (e ℕ.∸ m) , trans (reflexive (P.cong (p ^_) (P.sym (m+[n∸m]≡n m≤e))))
  (trans (^-+ p m (e ℕ.∸ m)) (*-comm _ _))

product-budget : ∀ {m k n} p (A : Matrix m k) (B : Matrix k n) (α : Fin m → Fin k → ℕ) (β : Fin k → Fin n → ℕ) →
  (∀ i j → p ^ α i j ∣ A i j) → (∀ j l → p ^ β j l ∣ B j l) →
  ∀ μ i l → (∀ j → μ ≤ α i j ℕ.+ β j l) → p ^ μ ∣ (A · B) i l
product-budget p A B α β hA hB μ i l small = ∣-sum (λ j → A i j * B j l) term
  where
  term : ∀ j → p ^ μ ∣ A i j * B j l
  term j = ∣-trans (^-∣ p (small j))
    (∣-trans (1# , trans (sym (^-+ p (α i j) (β j l))) (sym (*-identityˡ _))) (∣-* (hA i j) (hB j l)))

uniform-budget : ∀ {m k n} p g h (A : Matrix m k) (B : Matrix k n) →
  (∀ i j → p ^ g ∣ A i j) → (∀ j l → p ^ h ∣ B j l) → ∀ i l → p ^ (g ℕ.+ h) ∣ (A · B) i l
uniform-budget p g h A B hA hB i l = product-budget p A B (λ _ _ → g) (λ _ _ → h) hA hB (g ℕ.+ h) i l (λ _ → ≤-refl)
  where open import Data.Nat.Properties using (≤-refl)
