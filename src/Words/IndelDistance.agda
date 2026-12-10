{-# OPTIONS --safe --without-K #-}
-- Insertion–deletion distance and longest common subsequences.
--
-- For words over a type with decidable equality, the indel distance
-- d(u, v) and the length L(u, v) of a longest common subsequence are
-- computed by the usual recursions on the first letters. Results:
--   * d(u, v) + 2·L(u, v) = |u| + |v| (`indel-lcs`), hence
--     d(u, v) ≤ |u| + |v| and d(u, v) has the parity of |u| + |v|;
--   * words of equal length are at even distance (`indel-even`);
--   * d is symmetric (`indel-comm`) and d(u, v) = 0 exactly when u = v
--     (`indel-zero`, `indel-self`);
--   * L(u, v) is the length of a longest common subsequence: `witness`
--     computes a common subsequence of length L(u, v), and every common
--     subsequence is at most that long (`lcs-maximal`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/Combinatorics/Words/IndelDistance.lean,
--   `List.indelDist`, `List.indelDist_add_two_mul_lcsLength`,
--   `List.indelDist_comm`, `List.indelDist_le_length_add_length`,
--   `List.even_indelDist_of_length_eq`, `List.indelDist_pos`;
--   PaperLib/Combinatorics/Words/EditDistance.lean, `List.lcsLength`,
--   `List.lcs_sublist_left`, `List.lcs_sublist_right`, `List.length_lcs`,
--   `List.length_le_lcsLength_of_sublist`, `List.lcsLength_comm`
--   (direct ports; the optimality of d over indel sequences and the
--   triangle inequality are not ported).
-- Reference: V. I. Levenshtein, "Binary codes capable of correcting
-- deletions, insertions, and reversals", Soviet Physics Doklady 10 (1966).
open import Relation.Binary.Definitions using (DecidableEquality)
module Words.IndelDistance {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base
open import Data.Nat.Properties hiding (_≟_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (Dec; yes; no; ¬_)

-- Equal first letters: use the tails; otherwise drop one first letter.
private
  indel-step : ∀ {p} {P : Set p} → Dec P → ℕ → ℕ → ℕ → ℕ
  indel-step (yes _) s d₁ d₂ = s
  indel-step (no _) s d₁ d₂ = suc (d₁ ⊓ d₂)

  lcs-step : ∀ {p} {P : Set p} → Dec P → ℕ → ℕ → ℕ → ℕ
  lcs-step (yes _) s l₁ l₂ = suc s
  lcs-step (no _) s l₁ l₂ = l₁ ⊔ l₂

indel : List A → List A → ℕ
indel [] v = length v
indel (x ∷ u) [] = suc (length u)
indel (x ∷ u) (y ∷ v) = indel-step (x ≟ y) (indel u v) (indel u (y ∷ v)) (indel (x ∷ u) v)

lcs : List A → List A → ℕ
lcs [] v = 0
lcs (x ∷ u) [] = 0
lcs (x ∷ u) (y ∷ v) = lcs-step (x ≟ y) (lcs u v) (lcs u (y ∷ v)) (lcs (x ∷ u) v)

private
  -- If d₁ + 2l₁ = d₂ + 2l₂ then (d₁ ⊓ d₂) + 2(l₁ ⊔ l₂) = d₁ + 2l₁.
  min-max : ∀ d₁ l₁ d₂ l₂ → d₁ + 2 * l₁ ≡ d₂ + 2 * l₂ → (d₁ ⊓ d₂) + 2 * (l₁ ⊔ l₂) ≡ d₁ + 2 * l₁
  min-max d₁ l₁ d₂ l₂ e with ≤-total l₁ l₂
  ... | inj₁ l₁≤l₂ = begin
      (d₁ ⊓ d₂) + 2 * (l₁ ⊔ l₂)    ≡⟨ cong₂ (λ p q → p + 2 * q) (m≥n⇒m⊓n≡n d₂≤d₁) (m≤n⇒m⊔n≡n l₁≤l₂) ⟩
      d₂ + 2 * l₂                   ≡⟨ sym e ⟩
      d₁ + 2 * l₁  ∎
    where
    open ≡-Reasoning
    d₂≤d₁ : d₂ ≤ d₁
    d₂≤d₁ = +-cancelʳ-≤ (2 * l₂) d₂ d₁ (≤-trans (≤-reflexive (sym e)) (+-monoʳ-≤ d₁ (*-monoʳ-≤ 2 l₁≤l₂)))
  ... | inj₂ l₂≤l₁ = cong₂ (λ p q → p + 2 * q) (m≤n⇒m⊓n≡m d₁≤d₂) (m≥n⇒m⊔n≡m l₂≤l₁)
    where
    d₁≤d₂ : d₁ ≤ d₂
    d₁≤d₂ = +-cancelʳ-≤ (2 * l₁) d₁ d₂ (≤-trans (≤-reflexive e) (+-monoʳ-≤ d₂ (*-monoʳ-≤ 2 l₂≤l₁)))

  arith₁ : ∀ d l m n → d + 2 * l ≡ m + n → d + 2 * suc l ≡ suc m + suc n
  arith₁ d l m n e = trans (lhs d l) (trans (cong (_+ 2) e) (rhs m n))
    where
    lhs : ∀ d l → d + 2 * suc l ≡ (d + 2 * l) + 2
    lhs = solve-∀
    rhs : ∀ m n → (m + n) + 2 ≡ suc m + suc n
    rhs = solve-∀

private
  lcs-identity-step : ∀ {p} {P : Set p} (dec : Dec P) m n {s ls d₁ l₁ d₂ l₂} →
    s + 2 * ls ≡ m + n → d₁ + 2 * l₁ ≡ m + suc n → d₂ + 2 * l₂ ≡ suc m + n →
    indel-step dec s d₁ d₂ + 2 * lcs-step dec ls l₁ l₂ ≡ suc m + suc n
  lcs-identity-step (yes _) m n {s} {ls} e _ _ = arith₁ s ls m n e
  lcs-identity-step (no _) m n {s} {ls} {d₁} {l₁} {d₂} {l₂} _ e₁ e₂ = begin
    suc (d₁ ⊓ d₂) + 2 * (l₁ ⊔ l₂)     ≡⟨ cong suc (min-max d₁ l₁ d₂ l₂ (trans e₁ (trans (+-suc m n) (sym e₂)))) ⟩
    suc (d₁ + 2 * l₁)                  ≡⟨ cong suc e₁ ⟩
    suc (m + suc n)  ∎
    where open ≡-Reasoning

indel-lcs : ∀ u v → indel u v + 2 * lcs u v ≡ length u + length v
indel-lcs [] v = +-identityʳ (length v)
indel-lcs (x ∷ u) [] = cong suc (trans (+-identityʳ (length u)) (sym (+-identityʳ (length u))))
indel-lcs (x ∷ u) (y ∷ v) = lcs-identity-step (x ≟ y) (length u) (length v)
  (indel-lcs u v) (indel-lcs u (y ∷ v)) (indel-lcs (x ∷ u) v)

indel-≤ : ∀ u v → indel u v ≤ length u + length v
indel-≤ u v = ≤-trans (m≤m+n (indel u v) _) (≤-reflexive (indel-lcs u v))

private
  lcs-≤-step : ∀ {p} {P : Set p} (dec : Dec P) n {s l₁ l₂} → s ≤ n → l₁ ≤ suc n → l₂ ≤ n →
    lcs-step dec s l₁ l₂ ≤ suc n
  lcs-≤-step (yes _) n s≤ _ _ = s≤s s≤
  lcs-≤-step (no _) n _ l₁≤ l₂≤ = ⊔-lub l₁≤ (m≤n⇒m≤1+n l₂≤)

lcs-≤ʳ : ∀ u v → lcs u v ≤ length v
lcs-≤ʳ [] v = z≤n
lcs-≤ʳ (x ∷ u) [] = z≤n
lcs-≤ʳ (x ∷ u) (y ∷ v) = lcs-≤-step (x ≟ y) (length v) (lcs-≤ʳ u v) (lcs-≤ʳ u (y ∷ v)) (lcs-≤ʳ (x ∷ u) v)

indel-even : ∀ u v → length u ≡ length v → ∃ λ k → indel u v ≡ 2 * k
indel-even u v e = length v ∸ lcs u v , +-cancelʳ-≡ (2 * lcs u v) _ _ (begin
  indel u v + 2 * lcs u v                     ≡⟨ indel-lcs u v ⟩
  length u + length v                         ≡⟨ cong (_+ length v) e ⟩
  length v + length v                         ≡⟨ cong (length v +_) (sym (+-identityʳ (length v))) ⟩
  2 * length v                                ≡⟨ cong (2 *_) (sym (m∸n+n≡m lcs≤)) ⟩
  2 * ((length v ∸ lcs u v) + lcs u v)        ≡⟨ *-distribˡ-+ 2 (length v ∸ lcs u v) (lcs u v) ⟩
  2 * (length v ∸ lcs u v) + 2 * lcs u v  ∎)
  where
  open ≡-Reasoning
  lcs≤ = lcs-≤ʳ u v

------------------------------------------------------------------------
-- Symmetry and identity of indiscernibles

private
  comm-step : ∀ {x y : A} (dec : Dec (x ≡ y)) (dec′ : Dec (y ≡ x)) {s s′ d₁ d₂ d₁′ d₂′} →
    s ≡ s′ → d₁ ≡ d₂′ → d₂ ≡ d₁′ → indel-step dec s d₁ d₂ ≡ indel-step dec′ s′ d₁′ d₂′
  comm-step (yes _) (yes _) e _ _ = e
  comm-step (yes p) (no ¬q) _ _ _ = ⊥-elim (¬q (sym p))
  comm-step (no ¬p) (yes q) _ _ _ = ⊥-elim (¬p (sym q))
  comm-step (no _) (no _) {d₁ = d₁} {d₂} _ e₁ e₂ = cong suc (trans (⊓-comm d₁ d₂) (cong₂ _⊓_ e₂ e₁))

indel-comm : ∀ u v → indel u v ≡ indel v u
indel-comm [] [] = refl
indel-comm [] (y ∷ v) = refl
indel-comm (x ∷ u) [] = refl
indel-comm (x ∷ u) (y ∷ v) = comm-step (x ≟ y) (y ≟ x) (indel-comm u v) (indel-comm u (y ∷ v)) (indel-comm (x ∷ u) v)

private
  self-step : ∀ {x : A} (dec : Dec (x ≡ x)) {s d₁ d₂} → s ≡ 0 → indel-step dec s d₁ d₂ ≡ 0
  self-step (yes _) e = e
  self-step (no ¬p) _ = ⊥-elim (¬p refl)

  zero-step : ∀ {x y : A} {u v : List A} (dec : Dec (x ≡ y)) {s d₁ d₂} →
    (s ≡ 0 → u ≡ v) → indel-step dec s d₁ d₂ ≡ 0 → x ∷ u ≡ y ∷ v
  zero-step (yes refl) ih e = cong (_ ∷_) (ih e)
  zero-step (no _) ih ()

indel-self : ∀ u → indel u u ≡ 0
indel-self [] = refl
indel-self (x ∷ u) = self-step (x ≟ x) (indel-self u)

indel-zero : ∀ u v → indel u v ≡ 0 → u ≡ v
indel-zero [] [] _ = refl
indel-zero (x ∷ u) (y ∷ v) e = zero-step (x ≟ y) (indel-zero u v) e

------------------------------------------------------------------------
-- L(u, v) is the length of a longest common subsequence

private
  lcs-comm-step : ∀ {x y : A} (dec : Dec (x ≡ y)) (dec′ : Dec (y ≡ x)) {s s′ l₁ l₂ l₁′ l₂′} →
    s ≡ s′ → l₁ ≡ l₂′ → l₂ ≡ l₁′ → lcs-step dec s l₁ l₂ ≡ lcs-step dec′ s′ l₁′ l₂′
  lcs-comm-step (yes _) (yes _) e _ _ = cong suc e
  lcs-comm-step (yes p) (no ¬q) _ _ _ = ⊥-elim (¬q (sym p))
  lcs-comm-step (no ¬p) (yes q) _ _ _ = ⊥-elim (¬p (sym q))
  lcs-comm-step (no _) (no _) {l₁ = l₁} {l₂} _ e₁ e₂ = trans (⊔-comm l₁ l₂) (cong₂ _⊔_ e₂ e₁)

lcs-comm : ∀ u v → lcs u v ≡ lcs v u
lcs-comm [] [] = refl
lcs-comm [] (y ∷ v) = refl
lcs-comm (x ∷ u) [] = refl
lcs-comm (x ∷ u) (y ∷ v) = lcs-comm-step (x ≟ y) (y ≟ x) (lcs-comm u v) (lcs-comm u (y ∷ v)) (lcs-comm (x ∷ u) v)

lcs-nilʳ : ∀ u → lcs u [] ≡ 0
lcs-nilʳ [] = refl
lcs-nilʳ (x ∷ u) = refl

private
  step-≥₁ : ∀ {p} {P : Set p} (dec : Dec P) {s l₁ l₂} → l₁ ≤ suc s → l₁ ≤ lcs-step dec s l₁ l₂
  step-≥₁ (yes _) le = le
  step-≥₁ (no _) _ = m≤m⊔n _ _

  step-≥₂ : ∀ {p} {P : Set p} (dec : Dec P) {s l₁ l₂} → l₂ ≤ suc s → l₂ ≤ lcs-step dec s l₁ l₂
  step-≥₂ (yes _) le = le
  step-≥₂ (no _) _ = m≤n⊔m _ _

  step-≤ : ∀ {p} {P : Set p} (dec : Dec P) {s l₁ l₂ b} → s ≤ b → l₁ ≤ suc b → l₂ ≤ suc b → lcs-step dec s l₁ l₂ ≤ suc b
  step-≤ (yes _) s≤ _ _ = s≤s s≤
  step-≤ (no _) _ l₁≤ l₂≤ = ⊔-lub l₁≤ l₂≤

mutual
  -- Adding a first letter to u does not shorten the LCS …
  lcs-consˡ : ∀ x u v → lcs u v ≤ lcs (x ∷ u) v
  lcs-consˡ x [] v = z≤n
  lcs-consˡ x (a ∷ u) [] = z≤n
  lcs-consˡ x (a ∷ u) (b ∷ v) = step-≥₁ (x ≟ b) (lcs-cons-≤ʳ (a ∷ u) b v)

  -- … and adding a first letter to v lengthens it by at most one.
  lcs-cons-≤ʳ : ∀ u y v → lcs u (y ∷ v) ≤ suc (lcs u v)
  lcs-cons-≤ʳ [] y v = z≤n
  lcs-cons-≤ʳ (a ∷ u) y [] = step-≤ (a ≟ y) (≤-reflexive (lcs-nilʳ u))
    (≤-trans (lcs-cons-≤ʳ u y []) (s≤s (≤-reflexive (lcs-nilʳ u)))) z≤n
  lcs-cons-≤ʳ (a ∷ u) y (b ∷ v) = step-≤ (a ≟ y) (lcs-consˡ a u (b ∷ v))
    (≤-trans (lcs-cons-≤ʳ u y (b ∷ v)) (s≤s (lcs-consˡ a u (b ∷ v)))) (n≤1+n _)

lcs-consʳ : ∀ y u v → lcs u v ≤ lcs u (y ∷ v)
lcs-consʳ y u v = subst₂ _≤_ (lcs-comm v u) (lcs-comm (y ∷ v) u) (lcs-consˡ y v u)

open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_; []; _∷ʳ_; _∷_)

private
  keep-step : ∀ {x y : A} (dec : Dec (x ≡ y)) {s l₁ l₂ k} → x ≡ y → k ≤ s → suc k ≤ lcs-step dec s l₁ l₂
  keep-step (yes _) _ k≤ = s≤s k≤
  keep-step (no ¬p) p _ = ⊥-elim (¬p p)

-- Every common subsequence is at most L(u, v) long.
lcs-maximal : ∀ {w u v} → w ⊆ u → w ⊆ v → length w ≤ lcs u v
lcs-maximal {[]} _ _ = z≤n
lcs-maximal {u = x ∷ u} {v} (.x ∷ʳ p) q = ≤-trans (lcs-maximal p q) (lcs-consˡ x u v)
lcs-maximal {u = x ∷ u} {y ∷ v} (refl ∷ p) (.y ∷ʳ q) = ≤-trans (lcs-maximal (refl ∷ p) q) (lcs-consʳ y (x ∷ u) v)
lcs-maximal {u = x ∷ u} {y ∷ v} (refl ∷ p) (refl ∷ q) = keep-step (x ≟ y) refl (lcs-maximal p q)

-- A common subsequence of length L(u, v), computed alongside it.
Witness : List A → List A → Set a
Witness u v = Σ (List A) λ w → w ⊆ u × w ⊆ v × length w ≡ lcs u v

private
  nil⊆ : ∀ (v : List A) → [] ⊆ v
  nil⊆ [] = []
  nil⊆ (y ∷ v) = y ∷ʳ nil⊆ v

  witness-step : ∀ {x y : A} {u v} (dec : Dec (x ≡ y)) →
    Witness u v → Witness u (y ∷ v) → Witness (x ∷ u) v →
    Σ (List A) λ w → w ⊆ x ∷ u × w ⊆ y ∷ v × length w ≡ lcs-step dec (lcs u v) (lcs u (y ∷ v)) (lcs (x ∷ u) v)
  witness-step {x} (yes x≡y) (w , p , q , e) _ _ = x ∷ w , refl ∷ p , x≡y ∷ q , cong suc e
  witness-step {x} {y} {u} {v} (no _) _ (w₁ , p₁ , q₁ , e₁) (w₂ , p₂ , q₂ , e₂)
    with lcs (x ∷ u) v ≤? lcs u (y ∷ v)
  ... | yes l₂≤l₁ = w₁ , x ∷ʳ p₁ , q₁ , trans e₁ (sym (m≥n⇒m⊔n≡m l₂≤l₁))
  ... | no l₂≰l₁ = w₂ , p₂ , y ∷ʳ q₂ , trans e₂ (sym (m≤n⇒m⊔n≡n (<⇒≤ (≰⇒> l₂≰l₁))))

witness : ∀ u v → Witness u v
witness [] v = [] , [] , nil⊆ v , refl
witness (x ∷ u) [] = [] , nil⊆ (x ∷ u) , [] , refl
witness (x ∷ u) (y ∷ v) = witness-step (x ≟ y) (witness u v) (witness u (y ∷ v)) (witness (x ∷ u) v)
