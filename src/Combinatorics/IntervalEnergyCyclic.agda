{-# OPTIONS --safe --without-K #-}
-- The cyclic additive energy of an interval.
--
-- In ℤ/n (n = n₂ + 3, `Combinatorics.CycleArcs.add`) let S = {0, …, w − 1}
-- with 2(w − 1) < n. The ordered energy
--   E = #{(a, b, c, d) ∈ S⁴ : a + b ≡ c + d (mod n)}
-- equals the integer count `Combinatorics.IntervalQuadruples.quadruple-count w`
-- because sums of two elements of S are below n (`cyclic-interval`), so
-- 3E = 2w³ + w (`cyclic-closed`).
-- Source: HQC seed-free report §3; HQC hypergraph-counting note §1.
open import Data.Nat.Base using (ℕ)
module Combinatorics.IntervalEnergyCyclic (n₂ w : ℕ) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _∸_; _≤_; _<_; _<ᵇ_; _≡ᵇ_; z≤n; s≤s; _%_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m<n⇒m%n≡m)
open import Data.Fin.Base as F using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ-injective; toℕ<n; _≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Nullary using (does; yes; no)
open import Relation.Nullary.Reflects using (ofʸ; ofⁿ)
open import Relation.Binary.PropositionalEquality
open import Data.Empty using (⊥; ⊥-elim)
import Data.Nat.Tactic.RingSolver
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Combinatorics.CycleArcs n₂ using (n; add; add-toℕ)
open import Combinatorics.IntervalEnergy using (Σ<; energy)
open import Combinatorics.IntervalQuadruples using (ι; quadruple-count; quadruples)

-- The interval indicator and cyclic addition.
σ : Fin n → ℕ
σ a = ι (toℕ a <ᵇ w)

_⊕_ : Fin n → Fin n → Fin n
a ⊕ b = add (toℕ b) a

cyclic-energy : ℕ
cyclic-energy = sum {n} λ a → sum {n} λ b → sum {n} λ c → sum {n} λ d →
  σ a * σ b * σ c * σ d * ι (does ((a ⊕ b) ≟ (c ⊕ d)))

private
  <ᵇ-true : ∀ {x y} → x < y → (x <ᵇ y) ≡ true
  <ᵇ-true {x} {y} lt with x <ᵇ y | NP.<ᵇ-reflects-< x y
  ... | true | _ = refl
  ... | false | ofⁿ ¬lt = ⊥-elim (¬lt lt)

  <ᵇ-false : ∀ {x y} → (x < y → ⊥) → (x <ᵇ y) ≡ false
  <ᵇ-false {x} {y} ¬lt with x <ᵇ y | NP.<ᵇ-reflects-< x y
  ... | false | _ = refl
  ... | true | ofʸ lt = ⊥-elim (¬lt lt)

  Σ<-cong-lt : ∀ k {f g : ℕ → ℕ} → (∀ a → a < k → f a ≡ g a) → Σ< k f ≡ Σ< k g
  Σ<-cong-lt zero h = refl
  Σ<-cong-lt (suc k) h = cong₂ _+_ (Σ<-cong-lt k (λ a lt → h a (NP.m<n⇒m<1+n lt))) (h k NP.≤-refl)

  -- Fin sums as ℕ-indexed sums.
  Σ<-shift : ∀ k (f : ℕ → ℕ) → Σ< (suc k) f ≡ f 0 + Σ< k (λ j → f (suc j))
  Σ<-shift zero f = NP.+-comm 0 (f 0)
  Σ<-shift (suc k) f = trans (cong (_+ f (suc k)) (Σ<-shift k f)) (NP.+-assoc (f 0) _ _)

  fin-sum : ∀ k (f : ℕ → ℕ) → sum {k} (λ i → f (toℕ i)) ≡ Σ< k f
  fin-sum zero f = refl
  fin-sum (suc k) f = trans (cong (f 0 +_) (fin-sum k (λ j → f (suc j)))) (sym (Σ<-shift k f))

  -- Restricting to the interval: Σ_{a<k} [a < w]·f(a) = Σ_{a<w} f(a) for w ≤ k.
  restrict : ∀ k (f : ℕ → ℕ) → w ≤ k → Σ< k (λ a → ι (a <ᵇ w) * f a) ≡ Σ< w f
  restrict zero f w≤0 rewrite NP.n≤0⇒n≡0 w≤0 = refl
  restrict (suc k) f w≤ with w NP.≟ suc k
  ... | yes refl = cong₂ _+_ (Σ<-cong-lt k (λ a a<k → trans (cong (λ t → ι t * f a) (<ᵇ-true (NP.<-trans a<k (NP.n<1+n k)))) (NP.*-identityˡ (f a))))
                     (trans (cong (λ t → ι t * f k) (<ᵇ-true (NP.n<1+n k))) (NP.*-identityˡ (f k)))
  ... | no ne = trans (cong₂ _+_ (restrict k f (NP.≤-pred (NP.≤∧≢⇒< w≤ ne))) (cong (λ t → ι t * f k) (<ᵇ-false (λ lt → NP.<⇒≱ lt (NP.≤-pred (NP.≤∧≢⇒< w≤ ne)))))) (NP.+-identityʳ _)


private
  -- The summand as a function of the integer representatives.
  G : ℕ → ℕ → ℕ → ℕ → ℕ
  G x y z t = ι (x <ᵇ w) * (ι (y <ᵇ w) * (ι (z <ᵇ w) * (ι (t <ᵇ w) * ι (((x + y) % n) ≡ᵇ ((z + t) % n)))))

  test : ∀ (a b c d : Fin n) → does ((a ⊕ b) ≟ (c ⊕ d)) ≡ (((toℕ a + toℕ b) % n) ≡ᵇ ((toℕ c + toℕ d) % n))
  test a b c d with (a ⊕ b) ≟ (c ⊕ d) | ((toℕ a + toℕ b) % n) ≡ᵇ ((toℕ c + toℕ d) % n) in e
  ... | yes p | true = refl
  ... | no _ | false = refl
  ... | yes p | false = ⊥-elim (absurd (trans (sym (T-to (NP.≡⇒≡ᵇ _ _ (trans (sym (add-toℕ (toℕ b) a)) (trans (cong toℕ p) (add-toℕ (toℕ d) c)))))) e))
    where
    T-to : ∀ {x} → Data.Bool.Base.T x → x ≡ true
    T-to {true} _ = refl
    absurd : true ≡ false → ⊥
    absurd ()
    import Data.Bool.Base
  ... | no ne | true = ⊥-elim (ne (toℕ-injective (trans (add-toℕ (toℕ b) a) (trans (NP.≡ᵇ⇒≡ _ _ (subst Data.Bool.Base.T (sym e) _)) (sym (add-toℕ (toℕ d) c))))))
    where import Data.Bool.Base

  arrange : ∀ p q r s e → p * q * r * s * e ≡ p * (q * (r * (s * e)))
  arrange = Data.Nat.Tactic.RingSolver.solve-∀
    where import Data.Nat.Tactic.RingSolver

  -- Inside the interval the sums do not wrap.
  no-wrap : 2 * w ≤ suc n → ∀ x y → x < w → y < w → (x + y) % n ≡ x + y
  no-wrap 2w≤ x y x<w y<w = m<n⇒m%n≡m (NP.≤-pred (NP.≤-trans (NP.≤-reflexive (sym two)) (NP.≤-trans (NP.+-mono-≤ x<w y<w) (NP.≤-trans (NP.≤-reflexive double) 2w≤))))
    where
    two : suc x + suc y ≡ suc (suc (x + y))
    two = cong suc (NP.+-suc x y)
    double : w + w ≡ 2 * w
    double = cong (w +_) (sym (NP.+-identityʳ w))

  w≤n : 2 * w ≤ suc n → w ≤ n
  w≤n 2w≤ with w NP.≤? n
  ... | yes le = le
  ... | no gt = ⊥-elim (absurd (NP.+-cancelˡ-≤ (suc n) (suc n) 0 chain))
    where
    big = NP.≰⇒> gt
    absurd : suc n ≤ 0 → ⊥
    absurd ()
    chain : suc n + suc n ≤ suc n + 0
    chain = NP.≤-trans (NP.+-mono-≤ big big)
      (NP.≤-trans (NP.≤-reflexive (cong (w +_) (sym (NP.+-identityʳ w))))
        (NP.≤-trans 2w≤ (NP.≤-reflexive (sym (NP.+-identityʳ (suc n))))))

  Σ<-scale : ∀ k c (f : ℕ → ℕ) → Σ< k (λ a → c * f a) ≡ c * Σ< k f
  Σ<-scale zero c f = sym (NP.*-zeroʳ c)
  Σ<-scale (suc k) c f = trans (cong (_+ c * f k) (Σ<-scale k c f)) (sym (NP.*-distribˡ-+ c (Σ< k f) (f k)))

  -- One level: Σ_{z<n} c·([z < w]·f z) = c·Σ_{z<w} f z.
  level : 2 * w ≤ suc n → ∀ c (f : ℕ → ℕ) → Σ< n (λ z → c * (ι (z <ᵇ w) * f z)) ≡ c * Σ< w f
  level 2w≤ c f = trans (Σ<-scale n c _) (cong (c *_) (restrict n f (w≤n 2w≤)))

  E′ : ℕ → ℕ → ℕ → ℕ → ℕ
  E′ x y z t = ι (((x + y) % n) ≡ᵇ ((z + t) % n))

cyclic-interval : 2 * w ≤ suc n → cyclic-energy ≡ quadruple-count w
cyclic-interval 2w≤ = begin
  cyclic-energy
    ≡⟨ (sum-cong-≋ {n} λ a → sum-cong-≋ {n} λ b → sum-cong-≋ {n} λ c → sum-cong-≋ {n} λ d →
         trans (arrange (σ a) (σ b) (σ c) (σ d) _) (cong (λ e → σ a * (σ b * (σ c * (σ d * ι e)))) (test a b c d))) ⟩
  sum {n} (λ a → sum {n} λ b → sum {n} λ c → sum {n} λ d → G (toℕ a) (toℕ b) (toℕ c) (toℕ d))
    ≡⟨ (sum-cong-≋ {n} λ a → sum-cong-≋ {n} λ b → sum-cong-≋ {n} λ c → fin-sum n (G (toℕ a) (toℕ b) (toℕ c))) ⟩
  sum {n} (λ a → sum {n} λ b → sum {n} λ c → Σ< n (G (toℕ a) (toℕ b) (toℕ c)))
    ≡⟨ (sum-cong-≋ {n} λ a → sum-cong-≋ {n} λ b → fin-sum n (λ z → Σ< n (G (toℕ a) (toℕ b) z))) ⟩
  sum {n} (λ a → sum {n} λ b → Σ< n λ z → Σ< n (G (toℕ a) (toℕ b) z))
    ≡⟨ (sum-cong-≋ {n} λ a → fin-sum n (λ y → Σ< n λ z → Σ< n (G (toℕ a) y z))) ⟩
  sum {n} (λ a → Σ< n λ y → Σ< n λ z → Σ< n (G (toℕ a) y z))
    ≡⟨ fin-sum n (λ x → Σ< n λ y → Σ< n λ z → Σ< n (G x y z)) ⟩
  Σ< n (λ x → Σ< n λ y → Σ< n λ z → Σ< n λ t → G x y z t)
    ≡⟨ (Σ<-cong-lt n λ x _ → Σ<-cong-lt n λ y _ → Σ<-cong-lt n λ z _ →
         trans (Σ<-cong-lt n (λ t _ → assoc₃ (ι (x <ᵇ w)) (ι (y <ᵇ w)) (ι (z <ᵇ w)) (ι (t <ᵇ w)) (E′ x y z t)))
           (level 2w≤ (ι (x <ᵇ w) * (ι (y <ᵇ w) * ι (z <ᵇ w))) (E′ x y z))) ⟩
  Σ< n (λ x → Σ< n λ y → Σ< n λ z → ι (x <ᵇ w) * (ι (y <ᵇ w) * ι (z <ᵇ w)) * Σ< w (E′ x y z))
    ≡⟨ (Σ<-cong-lt n λ x _ → Σ<-cong-lt n λ y _ →
         trans (Σ<-cong-lt n (λ z _ → assoc₂ (ι (x <ᵇ w)) (ι (y <ᵇ w)) (ι (z <ᵇ w)) (Σ< w (E′ x y z))))
           (level 2w≤ (ι (x <ᵇ w) * ι (y <ᵇ w)) (λ z → Σ< w (E′ x y z)))) ⟩
  Σ< n (λ x → Σ< n λ y → ι (x <ᵇ w) * ι (y <ᵇ w) * Σ< w (λ z → Σ< w (E′ x y z)))
    ≡⟨ (Σ<-cong-lt n λ x _ → trans (Σ<-cong-lt n (λ y _ → NP.*-assoc (ι (x <ᵇ w)) (ι (y <ᵇ w)) _))
         (level 2w≤ (ι (x <ᵇ w)) (λ y → Σ< w (λ z → Σ< w (E′ x y z))))) ⟩
  Σ< n (λ x → ι (x <ᵇ w) * Σ< w (λ y → Σ< w (λ z → Σ< w (E′ x y z))))
    ≡⟨ restrict n (λ x → Σ< w (λ y → Σ< w (λ z → Σ< w (E′ x y z)))) (w≤n 2w≤) ⟩
  Σ< w (λ x → Σ< w λ y → Σ< w λ z → Σ< w (E′ x y z))
    ≡⟨ (Σ<-cong-lt w λ x x<w → Σ<-cong-lt w λ y y<w → Σ<-cong-lt w λ z z<w → Σ<-cong-lt w λ t t<w →
         cong₂ (λ u v → ι (u ≡ᵇ v)) (no-wrap 2w≤ x y x<w y<w) (no-wrap 2w≤ z t z<w t<w)) ⟩
  quadruple-count w ∎
  where
  open ≡-Reasoning
  _⟨_⟩_ : ∀ {A : Set} {p q r : A} → p ≡ q → (p ≡ q → q ≡ r → p ≡ r) → q ≡ r → p ≡ r
  u ⟨ g ⟩ v = g u v
  trans′ = trans
  assoc₃ : ∀ a b c d e → a * (b * (c * (d * e))) ≡ a * (b * c) * (d * e)
  assoc₃ = Data.Nat.Tactic.RingSolver.solve-∀
  assoc₂ : ∀ a b c x → a * (b * c) * x ≡ a * b * (c * x)
  assoc₂ = Data.Nat.Tactic.RingSolver.solve-∀

-- 3E = 2w³ + w for the interval in ℤ/n when 2(w − 1) < n.
cyclic-closed : 2 * w ≤ suc n → 3 * cyclic-energy ≡ 2 * (w * w * w) + w
cyclic-closed 2w≤ = trans (cong (3 *_) (trans (cyclic-interval 2w≤) (quadruples w))) (energy w)
