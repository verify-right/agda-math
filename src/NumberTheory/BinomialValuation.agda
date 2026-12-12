{-# OPTIONS --safe --without-K #-}
-- The p-adic valuation of a binomial coefficient.
--
-- C(m + n, m)·(m!·n!) = (m + n)!                            (`factorials`),
-- by Pascal's rule and double induction. For p prime, valuations add over
-- products (`NumberTheory.Valuation.multiply`) and v(k!) is Legendre's sum
-- (`NumberTheory.LegendreExact.factorial-factorization`), so
--   v_p(C(m + n, m)) + L(m) + L(n) = L(m + n)                   (`binomial-valuation`),
-- with L(k) = Σ_{i ≥ 1} ⌊k / pⁱ⌋. By Kummer's theorem the left valuation is
-- the number of carries when adding m and n in base p; that reading is not
-- formalized here.
-- Reference: A. M. Legendre, Théorie des nombres (1830); E. E. Kummer,
-- J. reine angew. Math. 44 (1852), 93–146, p. 116.
open import Data.Nat.Base using (ℕ)
module NumberTheory.BinomialValuation (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Combinatorics.SubsetRank using (C; C-empty)
open import NumberTheory.Legendre q using (legendre)
open import NumberTheory.Valuation q
open import NumberTheory.LegendreExact q using (factorial-factorization)

private
  C-diagonal : ∀ m → C m m ≡ 1
  C-diagonal zero = refl
  C-diagonal (suc m) = trans (cong₂ _+_ (C-diagonal m) (C-empty (n<1+n m))) refl

factorials : ∀ m n → C (m + n) m * (m ! * n !) ≡ (m + n) !
factorials zero n = trans (+-identityʳ (1 * n !)) (*-identityˡ (n !))
factorials (suc m) zero = trans (cong (λ k → C k (suc m) * (suc m ! * 1)) (+-identityʳ (suc m)))
  (trans (cong (_* (suc m ! * 1)) (C-diagonal (suc m)))
    (trans (*-identityˡ _) (trans (*-identityʳ _) (cong _! (sym (+-identityʳ (suc m)))))))
factorials (suc m) (suc n) = begin
  C (suc (m + suc n)) (suc m) * (suc m ! * suc n !)
    ≡⟨ *-distribʳ-+ (suc m ! * suc n !) (C (m + suc n) m) (C (m + suc n) (suc m)) ⟩
  C (m + suc n) m * (suc m ! * suc n !) + C (m + suc n) (suc m) * (suc m ! * suc n !)
    ≡⟨ cong₂ _+_ (trans (left (C (m + suc n) m) (m !) (suc n !) m) (cong (suc m *_) (factorials m (suc n))))
                 (trans (cong (λ k → C k (suc m) * (suc m ! * suc n !)) (+-suc m n))
                   (trans (right (C (suc m + n) (suc m)) (suc m !) (n !) n) (cong (suc n *_) (factorials (suc m) n)))) ⟩
  suc m * (m + suc n) ! + suc n * (suc m + n) !
    ≡⟨ cong (λ k → suc m * k ! + suc n * (suc m + n) !) (+-suc m n) ⟩
  suc m * (suc m + n) ! + suc n * (suc m + n) !
    ≡⟨ sum m n ((suc m + n) !) ⟩
  (suc m + suc n) * (suc m + n) !
    ≡⟨ cong (λ k → k * (suc m + n) !) (sym (cong suc (sym (+-suc m n)))) ⟩
  suc (suc m + n) !
    ≡⟨ cong _! (cong suc (sym (+-suc m n))) ⟩
  (suc m + suc n) ! ∎
  where
  open ≡-Reasoning
  -- C·((m+1)!·(n+1)!) = (m+1)·(C·(m!·(n+1)!))
  left : ∀ c a b k → c * (suc k * a * b) ≡ suc k * (c * (a * b))
  left = solve-∀
  right : ∀ c a b k → c * (a * (suc k * b)) ≡ suc k * (c * (a * b))
  right = solve-∀
  sum : ∀ a b f → suc a * f + suc b * f ≡ (suc a + suc b) * f
  sum a b f = sym (*-distribʳ-+ f (suc a) (suc b))

C-nonzero : ∀ m n → NonZero (C (m + n) m)
C-nonzero m n = ≢-nonZero (λ e → ≢-nonZero⁻¹ ((m + n) !) {{(m + n) !≢0}}
  (trans (sym (factorials m n)) (trans (cong (_* (m ! * n !)) e) refl)))

binomial-valuation : Prime p → ∀ m n →
  valuation (C (m + n) m) {{C-nonzero m n}} + (legendre m + legendre n) ≡ legendre (m + n)
binomial-valuation pp m n with factorial-factorization pp m | factorial-factorization pp n | factorial-factorization pp (m + n)
... | Fm , em | Fn , en | Fmn , emn =
  trans (cong (exponent FC +_) (cong₂ _+_ (sym em) (sym en)))
    (trans (exponent-unique P′ Fmn) emn)
  where
  FC = factorize (C (m + n) m) {{C-nonzero m n}}
  P = multiply pp FC (multiply pp Fm Fn)
  P′ : Factorization ((m + n) !)
  P′ = factorization (exponent P) (unit P) (trans (sym (factorials m n)) (equation P)) (coprime P)
