{-# OPTIONS --safe --without-K #-}
-- Shortest common supersequences.
--
-- A common supersequence of words u and v is a word s containing both as
-- subsequences. With L(u, v) the length of a longest common subsequence
-- (`Words.IndelDistance.lcs`):
--   * `scs u v` is a common supersequence (`scs-⊇ˡ`, `scs-⊇ʳ`) with
--     |scs u v| + L(u, v) = |u| + |v| (`scs-length`);
--   * every common supersequence s has |u| + |v| ≤ |s| + L(u, v)
--     (`supersequence-bound`), so `scs u v` is shortest
--     (`scs-shortest`).
-- Merging u and v along a longest common subsequence gives the shortest
-- supersequence; the two problems are dual.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/Combinatorics/Words/Supersequence.lean,
--   `List.scs`, `List.sublist_scs_left`, `List.sublist_scs_right`,
--   `List.scsLength_add_lcsLength`, `List.scsLength_le_length_of_sublist`,
--   `List.isLeast_common_superseq_length_scsLength` (direct port; the
--   source defines the length by its own recursion).
-- Reference: D. Maier, "The complexity of some problems on subsequences
-- and supersequences", J. ACM 25 (1978), 322–336; D. Gusfield,
-- Algorithms on Strings, Trees, and Sequences (1997), §11.6.
open import Relation.Binary.Definitions using (DecidableEquality)
module Words.Supersequence {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_; []; _∷ʳ_; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties hiding (_≟_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Words.IndelDistance _≟_ using (lcs; lcs-consˡ; lcs-consʳ)

private
  -- Equal first letters are shared; otherwise keep the side whose tail
  -- has the longer LCS with the other word.
  scs-step : ∀ {p q} {P : Set p} {Q : Set q} → Dec P → Dec Q → A → A →
    List A → List A → List A → List A
  scs-step (yes _) _ x y s s₁ s₂ = x ∷ s
  scs-step (no _) (yes _) x y s s₁ s₂ = y ∷ s₂
  scs-step (no _) (no _) x y s s₁ s₂ = x ∷ s₁

scs : List A → List A → List A
scs [] v = v
scs (x ∷ u) [] = x ∷ u
scs (x ∷ u) (y ∷ v) = scs-step (x ≟ y) (lcs u (y ∷ v) ≤? lcs (x ∷ u) v) x y
  (scs u v) (scs u (y ∷ v)) (scs (x ∷ u) v)

------------------------------------------------------------------------
-- Unfolding L on two nonempty words

lcs-same : ∀ {x y} u v → x ≡ y → lcs (x ∷ u) (y ∷ v) ≡ suc (lcs u v)
lcs-same {x} {y} u v p with x ≟ y
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p p)

------------------------------------------------------------------------
-- Length

private
  length-step : ∀ x y u v →
    length (scs u v) + lcs u v ≡ length u + length v →
    length (scs u (y ∷ v)) + lcs u (y ∷ v) ≡ length u + suc (length v) →
    length (scs (x ∷ u) v) + lcs (x ∷ u) v ≡ suc (length u) + length v →
    length (scs (x ∷ u) (y ∷ v)) + lcs (x ∷ u) (y ∷ v) ≡ suc (length u) + suc (length v)
  length-step x y u v e e₁ e₂ with x ≟ y | lcs u (y ∷ v) ≤? lcs (x ∷ u) v
  ... | yes p | _ = begin
    suc (length (scs u v)) + suc (lcs u v)        ≡⟨ cong suc (+-suc (length (scs u v)) (lcs u v)) ⟩
    suc (suc (length (scs u v) + lcs u v))        ≡⟨ cong (suc ∘ suc) e ⟩
    suc (suc (length u + length v))               ≡⟨ cong suc (sym (+-suc (length u) (length v))) ⟩
    suc (length u) + suc (length v)               ∎
    where open ≡-Reasoning
  ... | no ¬p | yes l₁≤l₂ = begin
    suc (length (scs (x ∷ u) v)) + (lcs u (y ∷ v) ⊔ lcs (x ∷ u) v)  ≡⟨ cong (suc (length (scs (x ∷ u) v)) +_) (m≤n⇒m⊔n≡n l₁≤l₂) ⟩
    suc (length (scs (x ∷ u) v) + lcs (x ∷ u) v)        ≡⟨ cong suc e₂ ⟩
    suc (suc (length u) + length v)                     ≡⟨ sym (+-suc (suc (length u)) (length v)) ⟩
    suc (length u) + suc (length v)                     ∎
    where open ≡-Reasoning
  ... | no ¬p | no l₁≰l₂ = begin
    suc (length (scs u (y ∷ v))) + (lcs u (y ∷ v) ⊔ lcs (x ∷ u) v)  ≡⟨ cong (suc (length (scs u (y ∷ v))) +_) (m≥n⇒m⊔n≡m (<⇒≤ (≰⇒> l₁≰l₂))) ⟩
    suc (length (scs u (y ∷ v)) + lcs u (y ∷ v))        ≡⟨ cong suc e₁ ⟩
    suc (length u) + suc (length v)                     ∎
    where open ≡-Reasoning

scs-length : ∀ u v → length (scs u v) + lcs u v ≡ length u + length v
scs-length [] v = +-identityʳ (length v)
scs-length (x ∷ u) [] = refl
scs-length (x ∷ u) (y ∷ v) = length-step x y u v (scs-length u v) (scs-length u (y ∷ v)) (scs-length (x ∷ u) v)

------------------------------------------------------------------------
-- Both words are subsequences

private
  nil⊆ : ∀ (v : List A) → [] ⊆ v
  nil⊆ [] = []
  nil⊆ (y ∷ v) = y ∷ʳ nil⊆ v

  refl⊆ : ∀ (v : List A) → v ⊆ v
  refl⊆ [] = []
  refl⊆ (y ∷ v) = refl ∷ refl⊆ v

  ⊇-step : ∀ x y u v →
    u ⊆ scs u v → v ⊆ scs u v →
    u ⊆ scs u (y ∷ v) → (y ∷ v) ⊆ scs u (y ∷ v) →
    (x ∷ u) ⊆ scs (x ∷ u) v → v ⊆ scs (x ∷ u) v →
    (x ∷ u) ⊆ scs (x ∷ u) (y ∷ v) × (y ∷ v) ⊆ scs (x ∷ u) (y ∷ v)
  ⊇-step x y u v p q p₁ q₁ p₂ q₂ with x ≟ y | lcs u (y ∷ v) ≤? lcs (x ∷ u) v
  ... | yes x≡y | _ = refl ∷ p , sym x≡y ∷ q
  ... | no _ | yes _ = y ∷ʳ p₂ , refl ∷ q₂
  ... | no _ | no _ = refl ∷ p₁ , x ∷ʳ q₁

scs-⊇ : ∀ u v → u ⊆ scs u v × v ⊆ scs u v
scs-⊇ [] v = nil⊆ v , refl⊆ v
scs-⊇ (x ∷ u) [] = refl⊆ (x ∷ u) , nil⊆ (x ∷ u)
scs-⊇ (x ∷ u) (y ∷ v) with scs-⊇ u v | scs-⊇ u (y ∷ v) | scs-⊇ (x ∷ u) v
... | p , q | p₁ , q₁ | p₂ , q₂ = ⊇-step x y u v p q p₁ q₁ p₂ q₂

scs-⊇ˡ : ∀ u v → u ⊆ scs u v
scs-⊇ˡ u v = proj₁ (scs-⊇ u v)

scs-⊇ʳ : ∀ u v → v ⊆ scs u v
scs-⊇ʳ u v = proj₂ (scs-⊇ u v)

------------------------------------------------------------------------
-- Lower bound for all common supersequences

private
  sub-length : ∀ {u s : List A} → u ⊆ s → length u ≤ length s
  sub-length [] = z≤n
  sub-length (y ∷ʳ p) = m≤n⇒m≤1+n (sub-length p)
  sub-length (_ ∷ p) = s≤s (sub-length p)

supersequence-bound : ∀ {u v s} → u ⊆ s → v ⊆ s → length u + length v ≤ length s + lcs u v
supersequence-bound {[]} {v} p q = ≤-trans (sub-length q) (m≤m+n _ _)
supersequence-bound {x ∷ u} {[]} p q = ≤-trans (≤-reflexive (+-identityʳ _)) (≤-trans (sub-length p) (m≤m+n _ _))
supersequence-bound {x ∷ u} {y ∷ v} (z ∷ʳ p) (.z ∷ʳ q) = m≤n⇒m≤1+n (supersequence-bound p q)
supersequence-bound {x ∷ u} {y ∷ v} {.x ∷ ys} (refl ∷ p) (.x ∷ʳ q) = begin
  suc (length u) + suc (length v)          ≤⟨ s≤s (supersequence-bound p q) ⟩
  suc (length ys + lcs u (y ∷ v))          ≤⟨ s≤s (+-monoʳ-≤ (length ys) (lcs-consˡ x u (y ∷ v))) ⟩
  suc (length ys + lcs (x ∷ u) (y ∷ v))    ∎
  where open ≤-Reasoning
supersequence-bound {x ∷ u} {y ∷ v} {.y ∷ ys} (.y ∷ʳ p) (refl ∷ q) = begin
  suc (length u) + suc (length v)          ≡⟨ +-suc (suc (length u)) (length v) ⟩
  suc (suc (length u) + length v)          ≤⟨ s≤s (supersequence-bound p q) ⟩
  suc (length ys + lcs (x ∷ u) v)          ≤⟨ s≤s (+-monoʳ-≤ (length ys) (lcs-consʳ y (x ∷ u) v)) ⟩
  suc (length ys + lcs (x ∷ u) (y ∷ v))    ∎
  where open ≤-Reasoning
supersequence-bound {x ∷ u} {y ∷ v} {s = .x ∷ s} (refl ∷ p) (y≡x ∷ q) = begin
  suc (length u) + suc (length v)        ≡⟨ cong suc (+-suc (length u) (length v)) ⟩
  suc (suc (length u + length v))        ≤⟨ s≤s (s≤s (supersequence-bound p q)) ⟩
  suc (suc (length s + lcs u v))         ≡⟨ cong suc (sym (+-suc _ _)) ⟩
  suc (length s + suc (lcs u v))         ≡⟨ cong (λ t → suc (length s + t)) (sym (lcs-same u v (sym y≡x))) ⟩
  suc (length s + lcs (x ∷ u) (y ∷ v))    ∎
  where open ≤-Reasoning

scs-shortest : ∀ {u v s} → u ⊆ s → v ⊆ s → length (scs u v) ≤ length s
scs-shortest {u} {v} {s} p q = +-cancelʳ-≤ (lcs u v) _ _ (begin
  length (scs u v) + lcs u v   ≡⟨ scs-length u v ⟩
  length u + length v          ≤⟨ supersequence-bound p q ⟩
  length s + lcs u v           ∎)
  where open ≤-Reasoning
