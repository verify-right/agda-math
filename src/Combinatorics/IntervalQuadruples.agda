{-# OPTIONS --safe --without-K #-}
-- Interval energy as a count of quadruples.
--
-- For the interval {0, …, w − 1},
--   #{(b, d) : a + b = c + d} = w − |a − c|        (a, c < w)     (`pairs`),
--   Σ_{a,c < w} (w − |a − c|) = w² + 2·Σ_{k<w} k²                  (`distance-sum`),
-- so the number of quadruples with a + b = c + d is
-- `Combinatorics.IntervalEnergy.energy-value w`, and 3E = 2w³ + w
-- (`quadruples`). In ℤ/n with 2(w − 1) < n the sums a + b never wrap, so
-- the same count is the cyclic additive energy of the interval.
-- Source: HQC seed-free report §3; HQC hypergraph-counting note §1.
module Combinatorics.IntervalQuadruples where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s; _≡ᵇ_; _≤ᵇ_; _<ᵇ_; ∣_-_∣)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Reflects using (ofʸ; ofⁿ)
open import Relation.Nullary using (¬_; yes; no)
import Data.Bool.Base
import Relation.Binary.Definitions
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Combinatorics.IntervalEnergy using (Σ<; squares; energy-value; energy)

ι : Bool → ℕ
ι true = 1
ι false = 0

private
  Σ<-cong : ∀ w {f g : ℕ → ℕ} → (∀ k → k < w → f k ≡ g k) → Σ< w f ≡ Σ< w g
  Σ<-cong zero h = refl
  Σ<-cong (suc w) h = cong₂ _+_ (Σ<-cong w (λ k lt → h k (NP.m<n⇒m<1+n lt))) (h w NP.≤-refl)

  Σ<-+ : ∀ w (f g : ℕ → ℕ) → Σ< w (λ k → f k + g k) ≡ Σ< w f + Σ< w g
  Σ<-+ zero f g = refl
  Σ<-+ (suc w) f g = trans (cong (_+ (f w + g w)) (Σ<-+ w f g)) (arrange (Σ< w f) (Σ< w g) (f w) (g w))
    where arrange : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
          arrange = solve-∀

  Σ<-const : ∀ w x → Σ< w (λ _ → x) ≡ w * x
  Σ<-const zero x = refl
  Σ<-const (suc w) x = trans (cong (_+ x) (Σ<-const w x)) (NP.+-comm (w * x) x)

  -- 2·Σ_{a<w} (a + 1) = w·(w + 1).
  triangle : ∀ w → 2 * Σ< w suc ≡ w * suc w
  triangle zero = refl
  triangle (suc w) = trans (NP.*-distribˡ-+ 2 (Σ< w suc) (suc w)) (trans (cong (_+ 2 * suc w) (triangle w)) (arrange w))
    where arrange : ∀ w → w * suc w + 2 * suc w ≡ suc w * suc (suc w)
          arrange = solve-∀

-- Σ_{a,c<w} (w − |a − c|).
distance-sum : ℕ → ℕ
distance-sum w = Σ< w (λ a → Σ< w (λ c → w ∸ ∣ a - c ∣))

private
  -- For a, c < w: (w + 1) − |a − c| = 1 + (w − |a − c|).
  grow : ∀ w a c → a < w → c < w → suc w ∸ ∣ a - c ∣ ≡ suc (w ∸ ∣ a - c ∣)
  grow w a c a<w c<w = NP.+-∸-assoc 1 dist≤
    where
    dist≤ : ∣ a - c ∣ ≤ w
    dist≤ with NP.≤-total a c
    ... | inj₁ a≤c = NP.≤-trans (NP.≤-reflexive (NP.m≤n⇒∣m-n∣≡n∸m a≤c)) (NP.≤-trans (NP.m∸n≤m c a) (NP.<⇒≤ c<w))
    ... | inj₂ c≤a = NP.≤-trans (NP.≤-reflexive (NP.m≤n⇒∣n-m∣≡n∸m c≤a)) (NP.≤-trans (NP.m∸n≤m a c) (NP.<⇒≤ a<w))
  -- (w + 1) − |a − w| = a + 1 for a ≤ w.
  edge : ∀ w a → a ≤ w → suc w ∸ ∣ a - w ∣ ≡ suc a
  edge w a a≤w = trans (cong (suc w ∸_) (NP.m≤n⇒∣m-n∣≡n∸m a≤w)) (trans (NP.+-∸-assoc 1 (NP.m∸n≤m w a)) (cong suc (NP.m∸[m∸n]≡n a≤w)))
  edge′ : ∀ w c → c ≤ w → suc w ∸ ∣ w - c ∣ ≡ suc c
  edge′ w c c≤w = trans (cong (suc w ∸_) (NP.∣-∣-comm w c)) (edge w c c≤w)



distance-energy : ∀ w → distance-sum w ≡ energy-value w
distance-energy zero = refl
distance-energy (suc w) = begin
  Σ< (suc w) (λ a → Σ< (suc w) (λ c → suc w ∸ ∣ a - c ∣))
    ≡⟨ cong₂ _+_ (Σ<-cong w (λ a a<w → cong₂ _+_ (Σ<-cong w (λ c c<w → grow w a c a<w c<w)) (edge w a (NP.<⇒≤ a<w))))
         (cong₂ _+_ (Σ<-cong w (λ c c<w → edge′ w c (NP.<⇒≤ c<w))) (cong (suc w ∸_) (NP.∣n-n∣≡0 w))) ⟩
  Σ< w (λ a → Σ< w (λ c → suc (w ∸ ∣ a - c ∣)) + suc a) + (Σ< w suc + suc w)
    ≡⟨ cong (_+ (Σ< w suc + suc w)) (trans (Σ<-+ w _ suc) (cong (_+ Σ< w suc) (trans (Σ<-cong w (λ a _ → trans (Σ<-+ w (λ _ → 1) (λ c → w ∸ ∣ a - c ∣)) (cong (_+ Σ< w (λ c → w ∸ ∣ a - c ∣)) (Σ<-const w 1)))) (trans (Σ<-+ w (λ _ → w * 1) (λ a → Σ< w (λ c → w ∸ ∣ a - c ∣))) (cong (_+ distance-sum w) (Σ<-const w (w * 1))))))) ⟩
  w * (w * 1) + distance-sum w + Σ< w suc + (Σ< w suc + suc w)
    ≡⟨ cong (λ t → w * (w * 1) + t + Σ< w suc + (Σ< w suc + suc w)) (distance-energy w) ⟩
  w * (w * 1) + energy-value w + Σ< w suc + (Σ< w suc + suc w)
    ≡⟨ arrange w (squares w) (Σ< w suc) ⟩
  energy-value w + 2 * Σ< w suc + (w * w + suc w)
    ≡⟨ cong (λ t → energy-value w + t + (w * w + suc w)) (triangle w) ⟩
  energy-value w + w * suc w + (w * w + suc w)
    ≡⟨ close w (squares w) ⟩
  energy-value (suc w) ∎
  where
  open ≡-Reasoning
  arrange : ∀ w q t → w * (w * 1) + (w * w + 2 * q) + t + (t + suc w) ≡ (w * w + 2 * q) + 2 * t + (w * w + suc w)
  arrange = solve-∀
  close : ∀ w q → (w * w + 2 * q) + w * suc w + (w * w + suc w) ≡ suc w * suc w + 2 * (q + w * w)
  close = solve-∀

------------------------------------------------------------------------
-- Pair counts.

private
  -- Boolean tests as propositions.
  ≤ᵇ-true : ∀ {x y} → x ≤ y → (x ≤ᵇ y) ≡ true
  ≤ᵇ-true {x} {y} le with x ≤ᵇ y | NP.≤ᵇ-reflects-≤ x y
  ... | true | _ = refl
  ... | false | ofⁿ ¬le = ⊥-elim (¬le le)
  ≤ᵇ-false : ∀ {x y} → ¬ x ≤ y → (x ≤ᵇ y) ≡ false
  ≤ᵇ-false {x} {y} ¬le with x ≤ᵇ y | NP.≤ᵇ-reflects-≤ x y
  ... | false | _ = refl
  ... | true | ofʸ le = ⊥-elim (¬le le)
  <ᵇ-true : ∀ {x y} → x < y → (x <ᵇ y) ≡ true
  <ᵇ-true {x} {y} lt with x <ᵇ y | NP.<ᵇ-reflects-< x y
  ... | true | _ = refl
  ... | false | ofⁿ ¬lt = ⊥-elim (¬lt lt)
  <ᵇ-false : ∀ {x y} → ¬ x < y → (x <ᵇ y) ≡ false
  <ᵇ-false {x} {y} ¬lt with x <ᵇ y | NP.<ᵇ-reflects-< x y
  ... | false | _ = refl
  ... | true | ofʸ lt = ⊥-elim (¬lt lt)
  ≡ᵇ-true : ∀ {x y} → x ≡ y → (x ≡ᵇ y) ≡ true
  ≡ᵇ-true {x} refl = T-to (NP.≡⇒≡ᵇ x x refl)
    where T-to : ∀ {b} → Data.Bool.Base.T b → b ≡ true
          T-to {true} _ = refl
  ≡ᵇ-false : ∀ {x y} → x ≢ y → (x ≡ᵇ y) ≡ false
  ≡ᵇ-false {x} {y} ne with x ≡ᵇ y in e
  ... | false = refl
  ... | true = ⊥-elim (ne (NP.≡ᵇ⇒≡ x y (subst Data.Bool.Base.T (sym e) _)))


  -- Σ_{d<w} [t = c + d] = [c ≤ t < c + w].
  point-d : ∀ w c t → Σ< w (λ d → ι (t ≡ᵇ c + d)) ≡ ι ((c ≤ᵇ t) ∧ (t <ᵇ c + w))
  point-d zero c t with c NP.≤? t
  ... | yes c≤t rewrite ≤ᵇ-true c≤t | <ᵇ-false {t} {c + 0} (λ lt → NP.<⇒≱ (NP.<-≤-trans lt (NP.≤-reflexive (NP.+-identityʳ c))) c≤t) = refl
  ... | no c≰t rewrite ≤ᵇ-false c≰t = refl
  point-d (suc w) c t = trans (cong (_+ ι (t ≡ᵇ c + w)) (point-d w c t)) step
    where
    step : ι ((c ≤ᵇ t) ∧ (t <ᵇ c + w)) + ι (t ≡ᵇ c + w) ≡ ι ((c ≤ᵇ t) ∧ (t <ᵇ c + suc w))
    step with NP.<-cmp t (c + w)
    ... | Relation.Binary.Definitions.tri< lt ne _ rewrite <ᵇ-true lt | ≡ᵇ-false ne | <ᵇ-true (NP.<-trans lt (NP.+-monoʳ-< c (NP.n<1+n w))) = NP.+-identityʳ _
    ... | Relation.Binary.Definitions.tri≈ ¬lt refl _ rewrite <ᵇ-false ¬lt | ≡ᵇ-true {c + w} refl | ≤ᵇ-true (NP.m≤m+n c w) | <ᵇ-true (NP.+-monoʳ-< c (NP.n<1+n w)) = refl
    ... | Relation.Binary.Definitions.tri> ¬lt ne gt rewrite <ᵇ-false ¬lt | ≡ᵇ-false ne | <ᵇ-false {t} {c + suc w} (λ lt′ → NP.<-irrefl refl (NP.<-≤-trans gt (NP.≤-pred (NP.≤-trans lt′ (NP.≤-reflexive (NP.+-suc c w)))))) with c ≤ᵇ t
    ...   | true = refl
    ...   | false = refl

private
  bool-ext : ∀ p q → (p ≡ true → q ≡ true) → (q ≡ true → p ≡ true) → p ≡ q
  bool-ext false false _ _ = refl
  bool-ext false true _ back = back refl
  bool-ext true false forth _ = sym (forth refl)
  bool-ext true true _ _ = refl

  ≤ᵇ-sound : ∀ {x y} → (x ≤ᵇ y) ≡ true → x ≤ y
  ≤ᵇ-sound {x} {y} e = NP.≤ᵇ⇒≤ x y (subst Data.Bool.Base.T (sym e) _)
  <ᵇ-sound : ∀ {x y} → (x <ᵇ y) ≡ true → x < y
  <ᵇ-sound {x} {y} e = NP.<ᵇ⇒< x y (subst Data.Bool.Base.T (sym e) _)

  ∧-true : ∀ {x y} → x ∧ y ≡ true → x ≡ true × y ≡ true
  ∧-true {true} {true} _ = refl , refl

  -- Σ_{b<w} [k ≤ b] = w − k.
  above : ∀ w k → Σ< w (λ b → ι (k ≤ᵇ b)) ≡ w ∸ k
  above zero k = sym (NP.0∸n≡0 k)
  above (suc w) k with k NP.≤? w
  ... | yes k≤w rewrite ≤ᵇ-true k≤w = trans (cong (_+ 1) (above w k)) (trans (NP.+-comm (w ∸ k) 1) (sym (NP.+-∸-assoc 1 k≤w)))
  ... | no k≰w rewrite ≤ᵇ-false k≰w = trans (NP.+-identityʳ _) (trans (above w k) (trans (NP.m≤n⇒m∸n≡0 (NP.<⇒≤ (NP.≰⇒> k≰w))) (sym (NP.m≤n⇒m∸n≡0 (NP.≰⇒> k≰w)))))

  -- Σ_{b<w} [b < k] = k for k ≤ w.
  below : ∀ w k → k ≤ w → Σ< w (λ b → ι (b <ᵇ k)) ≡ k
  below zero .zero z≤n = refl
  below (suc w) k k≤ with k NP.≟ suc w
  ... | yes refl rewrite <ᵇ-true (NP.n<1+n w) = trans (cong (_+ 1) (count-all w)) (NP.+-comm w 1)
    where
    count-all : ∀ w → Σ< w (λ b → ι (b <ᵇ suc w)) ≡ w
    count-all w = trans (Σ<-cong w (λ b lt → cong ι (<ᵇ-true (NP.<-trans lt (NP.n<1+n w))))) (trans (Σ<-const w 1) (NP.*-identityʳ w))
  ... | no ne rewrite <ᵇ-false {w} {k} (λ lt → ne (NP.≤-antisym k≤ lt)) = trans (NP.+-identityʳ _) (below w k (NP.≤-pred (NP.≤∧≢⇒< k≤ ne)))

-- #{(b, d) : a + b = c + d} = w − |a − c| for a, c < w.
pairs : ∀ w a c → a < w → c < w → Σ< w (λ b → Σ< w (λ d → ι (a + b ≡ᵇ c + d))) ≡ w ∸ ∣ a - c ∣
pairs w a c a<w c<w = trans (Σ<-cong w (λ b _ → point-d w c (a + b))) (by-order (NP.≤-total a c))
  where
  by-order : (a ≤ c) Data.Sum.Base.⊎ (c ≤ a) → Σ< w (λ b → ι ((c ≤ᵇ a + b) ∧ (a + b <ᵇ c + w))) ≡ w ∸ ∣ a - c ∣
  by-order (inj₁ a≤c) = trans (Σ<-cong w (λ b b<w → cong ι (bool-ext _ _ (λ h → ≤ᵇ-true (sub-le (≤ᵇ-sound (proj₁ (∧-true {c ≤ᵇ a + b} {a + b <ᵇ c + w} h)))))
      (λ h → cong₂ _∧_ (≤ᵇ-true (to (≤ᵇ-sound h))) (<ᵇ-true (NP.+-mono-≤-< a≤c b<w)) ⟨ trans ⟩ refl))))
    (trans (above w (c ∸ a)) (cong (w ∸_) (sym (NP.m≤n⇒∣m-n∣≡n∸m a≤c))))
    where
    _⟨_⟩_ : ∀ {A : Set} {x y z : A} → x ≡ y → (x ≡ y → y ≡ z → x ≡ z) → y ≡ z → x ≡ z
    p ⟨ f ⟩ q = f p q
    -- c ≤ a + b ⇔ c − a ≤ b.
    to : ∀ {b} → c ∸ a ≤ b → c ≤ a + b
    to {b} h = NP.≤-trans (NP.≤-reflexive (sym (NP.m+[n∸m]≡n a≤c))) (NP.+-monoʳ-≤ a h)
    sub-le : ∀ {b} → c ≤ a + b → c ∸ a ≤ b
    sub-le {b} h = NP.≤-trans (NP.∸-monoˡ-≤ a h) (NP.≤-reflexive (NP.m+n∸m≡n a b))
  by-order (inj₂ c≤a) = trans (Σ<-cong w (λ b b<w → cong ι (bool-ext _ _
      (λ h → <ᵇ-true (shift-lt (<ᵇ-sound (proj₂ (∧-true {c ≤ᵇ a + b} {a + b <ᵇ c + w} h)))))
      (λ h → cong₂ _∧_ (≤ᵇ-true (NP.≤-trans c≤a (NP.m≤m+n a b))) (<ᵇ-true (unshift (<ᵇ-sound h)))))))
    (trans (below w (w ∸ (a ∸ c)) (NP.m∸n≤m w (a ∸ c))) (cong (w ∸_) (sym (NP.m≤n⇒∣n-m∣≡n∸m c≤a))))
    where
    shift-lt : ∀ {b} → a + b < c + w → b < w ∸ (a ∸ c)
    δ = a ∸ c
    a≡ : a ≡ c + δ
    a≡ = sym (NP.m+[n∸m]≡n c≤a)
    δ≤w : δ ≤ w
    δ≤w = NP.≤-trans (NP.m∸n≤m a c) (NP.<⇒≤ a<w)
    shift-lt {b} h = NP.m+n≤o⇒m≤o∸n (suc b) {δ} (NP.≤-trans (NP.≤-reflexive (arr b)) (NP.+-cancelˡ-≤ c _ _ (NP.≤-trans (NP.≤-reflexive (arr′ b)) h)))
      where
      arr : ∀ b → suc b + δ ≡ suc (δ + b)
      arr b = cong suc (NP.+-comm b δ)
      arr′ : ∀ b → c + suc (δ + b) ≡ suc (a + b)
      arr′ b = trans (NP.+-suc c (δ + b)) (cong suc (trans (sym (NP.+-assoc c δ b)) (cong (_+ b) (sym a≡))))
    unshift : ∀ {b} → b < w ∸ (a ∸ c) → a + b < c + w
    unshift {b} h = NP.≤-trans (NP.≤-reflexive (sym arr)) (NP.+-monoʳ-≤ c (NP.≤-trans (NP.≤-reflexive (cong suc (NP.+-comm δ b))) (NP.m≤o∸n⇒m+n≤o (suc b) δ≤w h)))
      where
      arr : c + suc (δ + b) ≡ suc (a + b)
      arr = trans (NP.+-suc c (δ + b)) (cong suc (trans (sym (NP.+-assoc c δ b)) (cong (_+ b) (sym a≡))))

private
  Σ<-comm : ∀ u v (f : ℕ → ℕ → ℕ) → Σ< u (λ x → Σ< v (λ y → f x y)) ≡ Σ< v (λ y → Σ< u (λ x → f x y))
  Σ<-comm zero v f = sym (zeros v)
    where zeros : ∀ v → Σ< v (λ _ → 0) ≡ 0
          zeros zero = refl
          zeros (suc v) = trans (NP.+-identityʳ _) (zeros v)
  Σ<-comm (suc u) v f = trans (cong (_+ Σ< v (f u)) (Σ<-comm u v f)) (sym (Σ<-+ v (λ y → Σ< u (λ x → f x y)) (f u)))

-- Quadruples a, b, c, d < w with a + b = c + d.
quadruple-count : ℕ → ℕ
quadruple-count w = Σ< w (λ a → Σ< w (λ b → Σ< w (λ c → Σ< w (λ d → ι (a + b ≡ᵇ c + d)))))

quadruples : ∀ w → quadruple-count w ≡ energy-value w
quadruples w = trans (Σ<-cong w (λ a a<w → trans (Σ<-comm w w (λ b c → Σ< w (λ d → ι (a + b ≡ᵇ c + d))))
    (Σ<-cong w (λ c c<w → pairs w a c a<w c<w))))
  (distance-energy w)

-- 3E = 2w³ + w.
energy-closed : ∀ w → 3 * quadruple-count w ≡ 2 * (w * w * w) + w
energy-closed w = trans (cong (3 *_) (quadruples w)) (energy w)
