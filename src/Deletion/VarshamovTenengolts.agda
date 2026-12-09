{-# OPTIONS --safe --without-K #-}
-- Varshamov–Tenengolts codes correct one deletion.
--
-- Words are lists of bits x₁ … x_N. The VT weight is W(x) = Σ i·xᵢ
-- (positions counted from 1), and VT_a(N) is the set of words of length N
-- with W(x) ≡ a (mod N + 1).
--
-- Inserting bit b at position d (0 ≤ d ≤ |y|) into y shifts the weight by
--   W(ins d b y) = W(y) + R + [b]·(d + 1)                    (`shift`),
-- where R is the number of ones of y after position d (Levenshtein's
-- identity). For b = 0 the shift is R ≤ |y|₁; for b = 1 it is
-- 1 + |y|₁ + L, where L is the number of zeros before position d. Both
-- lie below |y| + 2 = N + 1, so the residue of W(x) determines the shift,
-- the shift determines b and R (resp. L), and inserting a 0 at two
-- positions with the same R (a 1 at two positions with the same L) gives
-- the same word (`ins-zero-run`, `ins-one-run`). Hence two codewords of
-- VT_a(N) with a common single-deletion result are equal (`unique`), and
-- the search decoder `decode` recovers every codeword from any of its
-- single deletions (`decode-correct`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/DeletionCode/VarshamovTenengolts.lean,
--   `PaperLib.DeletionCode.vtWeight_insertNth` (`shift`),
--   `PaperLib.DeletionCode.isDeletionCode_vtCode` (`unique`, here for
--   lists and ℕ residues instead of `Fin N → Bool` and `ZMod (N + 1)`).
--   `decode` is an exhaustive decoder; Levenshtein's linear-time decoder
--   `PaperLib.DeletionCode.vtDecode` is not ported here.
-- Reference: V. I. Levenshtein, "Binary codes capable of correcting
-- deletions, insertions, and reversals", Soviet Physics Doklady 10 (1966),
-- 707–710.
module Deletion.VarshamovTenengolts where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; drop; take)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod
open import Data.Product.Base using (_×_; _,_; ∃; ∃-syntax)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.Empty
import Data.Bool.Base
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open ≡-Reasoning

Word : Set
Word = List Bool

bit : Bool → ℕ
bit true = 1
bit false = 0

ones zeros : Word → ℕ
ones [] = 0
ones (b ∷ y) = bit b + ones y
zeros [] = 0
zeros (true ∷ y) = zeros y
zeros (false ∷ y) = suc (zeros y)

ones+zeros : ∀ y → ones y + zeros y ≡ length y
ones+zeros [] = refl
ones+zeros (true ∷ y) = cong suc (ones+zeros y)
ones+zeros (false ∷ y) = trans (+-suc (ones y) (zeros y)) (cong suc (ones+zeros y))

-- Weight with positions starting at i: Wᵢ(y) = Σ_k (i + k)·y_k.
weightFrom : ℕ → Word → ℕ
weightFrom i [] = 0
weightFrom i (b ∷ y) = bit b * i + weightFrom (suc i) y

weight : Word → ℕ
weight = weightFrom 1

weightFrom-suc : ∀ i y → weightFrom (suc i) y ≡ weightFrom i y + ones y
weightFrom-suc i [] = refl
weightFrom-suc i (b ∷ y) =
  trans (cong (bit b * suc i +_) (weightFrom-suc (suc i) y)) (arith (bit b) i (weightFrom (suc i) y) (ones y))
  where
  arith : ∀ β i w o → β * suc i + (w + o) ≡ (β * i + w) + (β + o)
  arith = solve-∀

-- Insertion of a bit at position d; positions beyond the end append.
ins : ℕ → Bool → Word → Word
ins zero b y = b ∷ y
ins (suc d) b [] = b ∷ []
ins (suc d) b (c ∷ y) = c ∷ ins d b y

-- Deletion of position d.
del : ℕ → Word → Word
del d [] = []
del zero (c ∷ y) = y
del (suc d) (c ∷ y) = c ∷ del d y

at : ℕ → Word → Bool
at d [] = false
at zero (c ∷ y) = c
at (suc d) (c ∷ y) = at d y

ins-del : ∀ d x → d < length x → ins d (at d x) (del d x) ≡ x
ins-del zero (c ∷ x) _ = refl
ins-del (suc d) (c ∷ x) (s≤s d<) = cong (c ∷_) (ins-del d x d<)

length-del : ∀ d x → d < length x → suc (length (del d x)) ≡ length x
length-del zero (c ∷ x) _ = refl
length-del (suc d) (c ∷ x) (s≤s d<) = cong suc (length-del d x d<)

length-ins : ∀ d b y → length (ins d b y) ≡ suc (length y)
length-ins zero b y = refl
length-ins (suc d) b [] = refl
length-ins (suc d) b (c ∷ y) = cong suc (length-ins d b y)

------------------------------------------------------------------------
-- Levenshtein's shift identity

shiftFrom : ∀ i d b y → d ≤ length y →
  weightFrom i (ins d b y) ≡ weightFrom i y + ones (drop d y) + bit b * (i + d)
shiftFrom i zero b y _ = begin
  bit b * i + weightFrom (suc i) y       ≡⟨ cong (bit b * i +_) (weightFrom-suc i y) ⟩
  bit b * i + (weightFrom i y + ones y)  ≡⟨ cong (λ k → bit b * i + (weightFrom i y + ones y))
                                                 (sym (+-identityʳ i)) ⟩
  _                                      ≡⟨ arith (bit b) i (weightFrom i y) (ones y) ⟩
  weightFrom i y + ones y + bit b * (i + 0)  ∎
  where
  arith : ∀ β i w o → β * i + (w + o) ≡ w + o + β * (i + 0)
  arith = solve-∀
shiftFrom i (suc d) b (c ∷ y) (s≤s d≤) = begin
  bit c * i + weightFrom (suc i) (ins d b y)
    ≡⟨ cong (bit c * i +_) (shiftFrom (suc i) d b y d≤) ⟩
  bit c * i + (weightFrom (suc i) y + ones (drop d y) + bit b * (suc i + d))
    ≡⟨ arith (bit c) (bit b) i d (weightFrom (suc i) y) (ones (drop d y)) ⟩
  (bit c * i + weightFrom (suc i) y) + ones (drop d y) + bit b * (i + suc d)  ∎
  where
  arith : ∀ γ β i d w r → γ * i + (w + r + β * (suc i + d)) ≡ (γ * i + w) + r + β * (i + suc d)
  arith = solve-∀

shift : ∀ d b y → d ≤ length y → weight (ins d b y) ≡ weight y + ones (drop d y) + bit b * suc d
shift = shiftFrom 1

------------------------------------------------------------------------
-- Run invariance

ones-drop≤ : ∀ d y → ones (drop d y) ≤ ones y
ones-drop≤ zero y = ≤-refl
ones-drop≤ (suc d) [] = z≤n
ones-drop≤ (suc d) (b ∷ y) = ≤-trans (ones-drop≤ d y) (m≤n+m (ones y) (bit b))

zeros-take≥0 : ∀ d y → zeros (take d y) ≤ zeros y
zeros-take≥0 zero y = z≤n
zeros-take≥0 (suc d) [] = z≤n
zeros-take≥0 (suc d) (true ∷ y) = zeros-take≥0 d y
zeros-take≥0 (suc d) (false ∷ y) = s≤s (zeros-take≥0 d y)

-- Moving a 0 forward over a block without ones does not change the word.
ins-zero-run : ∀ d d′ y → ones (drop d y) ≡ ones (drop d′ y) → ins d false y ≡ ins d′ false y
ins-zero-run zero zero y e = refl
ins-zero-run zero (suc d′) [] e = refl
ins-zero-run (suc d) zero [] e = refl
ins-zero-run (suc d) (suc d′) [] e = refl
ins-zero-run (suc d) (suc d′) (c ∷ y) e = cong (c ∷_) (ins-zero-run d d′ y e)
ins-zero-run zero (suc d′) (true ∷ y) e =
  ⊥-elim (<⇒≱ (s≤s (ones-drop≤ d′ y)) (≤-reflexive e))
ins-zero-run zero (suc d′) (false ∷ y) e = cong (false ∷_) (ins-zero-run zero d′ y e)
ins-zero-run (suc d) zero (true ∷ y) e =
  ⊥-elim (<⇒≱ (s≤s (ones-drop≤ d y)) (≤-reflexive (sym e)))
ins-zero-run (suc d) zero (false ∷ y) e = cong (false ∷_) (ins-zero-run d zero y e)

-- Moving a 1 over a block without zeros does not change the word.
ins-one-run : ∀ d d′ y → zeros (take d y) ≡ zeros (take d′ y) → ins d true y ≡ ins d′ true y
ins-one-run zero zero y e = refl
ins-one-run zero (suc d′) [] e = refl
ins-one-run (suc d) zero [] e = refl
ins-one-run (suc d) (suc d′) [] e = refl
ins-one-run (suc d) (suc d′) (true ∷ y) e = cong (true ∷_) (ins-one-run d d′ y e)
ins-one-run (suc d) (suc d′) (false ∷ y) e = cong (false ∷_) (ins-one-run d d′ y (suc-injective e))
ins-one-run zero (suc d′) (true ∷ y) e = cong (true ∷_) (ins-one-run zero d′ y e)
ins-one-run zero (suc d′) (false ∷ y) ()
ins-one-run (suc d) zero (true ∷ y) e = cong (true ∷_) (ins-one-run d zero y e)
ins-one-run (suc d) zero (false ∷ y) ()

------------------------------------------------------------------------
-- The shift of a 1 in terms of zeros on the left

ones-take-drop : ∀ d y → ones (take d y) + ones (drop d y) ≡ ones y
ones-take-drop zero y = refl
ones-take-drop (suc d) [] = refl
ones-take-drop (suc d) (b ∷ y) = trans (+-assoc (bit b) _ _) (cong (bit b +_) (ones-take-drop d y))

length-take : ∀ d y → d ≤ length y → ones (take d y) + zeros (take d y) ≡ d
length-take d y d≤ = trans (ones+zeros (take d y)) (Data.List.Properties.length-take d y)
                       |> λ e → trans e (m≤n⇒m⊓n≡m d≤)
  where
  import Data.List.Properties
  _|>_ : ∀ {A B : Set} → A → (A → B) → B
  x |> f = f x

one-shift : ∀ d y → d ≤ length y → ones (drop d y) + suc d ≡ suc (ones y + zeros (take d y))
one-shift d y d≤ = begin
  ones (drop d y) + suc d                                       ≡⟨ cong (λ k → ones (drop d y) + suc k) (sym (length-take d y d≤)) ⟩
  ones (drop d y) + suc (ones (take d y) + zeros (take d y))    ≡⟨ arith (ones (drop d y)) (ones (take d y)) (zeros (take d y)) ⟩
  suc ((ones (take d y) + ones (drop d y)) + zeros (take d y))  ≡⟨ cong (λ k → suc (k + zeros (take d y))) (ones-take-drop d y) ⟩
  suc (ones y + zeros (take d y))                               ∎
  where
  arith : ∀ r o z → r + suc (o + z) ≡ suc ((o + r) + z)
  arith = solve-∀

------------------------------------------------------------------------
-- Residues

instance
  nonZero-suc : ∀ {n} → NonZero (suc n)
  nonZero-suc = _

mod-cancel : ∀ M .{{_ : NonZero M}} x t → t < M → (x + t) % M ≡ x % M → t ≡ 0
mod-cancel M x t t<M e with x % M | m%n<n x M | lemma
  where
  lemma : ((x % M) + t) % M ≡ x % M
  lemma = trans (trans (cong (λ k → (x % M + k) % M) (sym (m<n⇒m%n≡m t<M)))
                       (sym (%-distribˡ-+ x t M))) e
... | r | r<M | e′ with r + t <? M
...   | yes r+t<M = +-cancelˡ-≡ r t 0 (trans (trans (sym (m<n⇒m%n≡m r+t<M)) e′) (sym (+-identityʳ r)))
...   | no r+t≮M = ⊥-elim (<-irrefl refl (subst (_< M) t≡M t<M))
  where
  s : ℕ
  s = r + t ∸ M
  M≤ : M ≤ r + t
  M≤ = ≮⇒≥ r+t≮M
  split : r + t ≡ s + M
  split = trans (sym (m∸n+n≡m M≤)) refl
  s<M : s < M
  s<M = +-cancelʳ-< M s M (subst (_< M + M) split (+-mono-< r<M t<M))
    where open import Data.Nat.Properties using (+-cancelʳ-<)
  s≡r : s ≡ r
  s≡r = begin
    s             ≡⟨ sym (m<n⇒m%n≡m s<M) ⟩
    s % M         ≡⟨ sym ([m+n]%n≡m%n s M) ⟩
    (s + M) % M   ≡⟨ cong (_% M) (sym split) ⟩
    (r + t) % M   ≡⟨ e′ ⟩
    r             ∎
  t≡M : t ≡ M
  t≡M = +-cancelˡ-≡ r t M (trans split (cong (_+ M) s≡r))

residue-unique : ∀ M .{{_ : NonZero M}} w δ δ′ → δ < M → δ′ < M → (w + δ) % M ≡ (w + δ′) % M → δ ≡ δ′
residue-unique M w δ δ′ δ< δ′< e with ≤-total δ δ′
... | inj₁ δ≤δ′ = sym (trans (sym (m∸n+n≡m δ≤δ′)) (cong (_+ δ) t≡0))
  where
  t = δ′ ∸ δ
  t≡0 : t ≡ 0
  t≡0 = mod-cancel M (w + δ) t (≤-<-trans (m∸n≤m δ′ δ) δ′<)
          (trans (cong (_% M) (trans (+-assoc w δ t) (cong (w +_) (m+[n∸m]≡n δ≤δ′)))) (sym e))
... | inj₂ δ′≤δ = trans (sym (m∸n+n≡m δ′≤δ)) (cong (_+ δ′) t≡0)
  where
  t = δ ∸ δ′
  t≡0 : t ≡ 0
  t≡0 = mod-cancel M (w + δ′) t (≤-<-trans (m∸n≤m δ δ′) δ<)
          (trans (cong (_% M) (trans (+-assoc w δ′ t) (cong (w +_) (m+[n∸m]≡n δ′≤δ)))) e)

------------------------------------------------------------------------
-- Uniqueness

-- The code VT_a(N): words of length N with weight ≡ a mod N + 1.
VT : ℕ → ℕ → Word → Set
VT N a x = length x ≡ N × weight x % suc N ≡ a % suc N

δ : ℕ → Bool → Word → ℕ
δ d b y = ones (drop d y) + bit b * suc d

δ-false : ∀ d y → δ d false y ≡ ones (drop d y)
δ-false d y = +-identityʳ _

δ-true : ∀ d y → d ≤ length y → δ d true y ≡ suc (ones y + zeros (take d y))
δ-true d y d≤ = trans (cong (ones (drop d y) +_) (+-identityʳ (suc d))) (one-shift d y d≤)

δ< : ∀ d b y → d ≤ length y → δ d b y < suc (suc (length y))
δ< d false y d≤ = s≤s (m≤n⇒m≤1+n (≤-trans (≤-reflexive (δ-false d y))
                        (≤-trans (ones-drop≤ d y) (≤-trans (m≤m+n (ones y) (zeros y)) (≤-reflexive (ones+zeros y))))))
δ< d true y d≤ = s≤s (≤-trans (≤-reflexive (δ-true d y d≤))
                       (s≤s (≤-trans (+-monoʳ-≤ (ones y) (zeros-take≥0 d y)) (≤-reflexive (ones+zeros y)))))

unique : ∀ N a d d′ b b′ y → d ≤ length y → d′ ≤ length y →
  VT N a (ins d b y) → VT N a (ins d′ b′ y) → ins d b y ≡ ins d′ b′ y
unique N a d d′ b b′ y d≤ d′≤ (len , wx) (_ , wx′) = by-bits b b′ shift-eq
  where
  N≡ : N ≡ suc (length y)
  N≡ = trans (sym len) (length-ins d b y)
  M = suc N
  residues : (weight y + δ d b y) % M ≡ (weight y + δ d′ b′ y) % M
  residues = begin
    (weight y + δ d b y) % M     ≡⟨ cong (_% M) (sym (trans (shift d b y d≤) (+-assoc (weight y) (ones (drop d y)) (bit b * suc d)))) ⟩
    weight (ins d b y) % M       ≡⟨ trans wx (sym wx′) ⟩
    weight (ins d′ b′ y) % M     ≡⟨ cong (_% M) (trans (shift d′ b′ y d′≤) (+-assoc (weight y) (ones (drop d′ y)) (bit b′ * suc d′))) ⟩
    (weight y + δ d′ b′ y) % M   ∎
  bound : ∀ d b → d ≤ length y → δ d b y < M
  bound d b d≤ = subst (λ k → δ d b y < suc k) (sym N≡) (δ< d b y d≤)
  shift-eq : δ d b y ≡ δ d′ b′ y
  shift-eq = residue-unique M (weight y) _ _ (bound d b d≤) (bound d′ b′ d′≤) residues
  small : ∀ d → δ d false y ≤ ones y
  small d = ≤-trans (≤-reflexive (δ-false d y)) (ones-drop≤ d y)
  large : ∀ d → d ≤ length y → ones y < δ d true y
  large d d≤ = ≤-trans (s≤s (m≤m+n (ones y) _)) (≤-reflexive (sym (δ-true d y d≤)))
  by-bits : ∀ b b′ → δ d b y ≡ δ d′ b′ y → ins d b y ≡ ins d′ b′ y
  by-bits false false e = ins-zero-run d d′ y (trans (sym (δ-false d y)) (trans e (δ-false d′ y)))
  by-bits true true e = ins-one-run d d′ y
    (+-cancelˡ-≡ (ones y) _ _ (suc-injective (trans (sym (δ-true d y d≤)) (trans e (δ-true d′ y d′≤)))))
  by-bits false true e = ⊥-elim (<⇒≱ (large d′ d′≤) (≤-trans (≤-reflexive (sym e)) (small d)))
  by-bits true false e = ⊥-elim (<⇒≱ (large d d≤) (≤-trans (≤-reflexive e) (small d′)))

------------------------------------------------------------------------
-- Decoding

-- Insertions at positions d, d + 1, …, d + k − 1, each with both bits.
positions : ℕ → ℕ → List (ℕ × Bool)
positions zero d = []
positions (suc k) d = (d , false) ∷ (d , true) ∷ positions k (suc d)

candidates : Word → List (ℕ × Bool)
candidates y = positions (suc (length y)) 0

first : ∀ {A : Set} → (A → Bool) → List A → Maybe A
first p [] = nothing
first p (a ∷ as) = if p a then just a else first p as

test : ℕ → Word → ℕ × Bool → Bool
test a y (d , b) = weight (ins d b y) % suc (suc (length y)) ≡ᵇ a % suc (suc (length y))

-- Try every single-bit insertion and return the first one in VT_a.
decode : ℕ → Word → Maybe Word
decode a y = Data.Maybe.Base.map (λ (d , b) → ins d b y) (first (test a y) (candidates y))
  where import Data.Maybe.Base

-- `first` returns an element satisfying p that satisfies every invariant Q
-- of the list, provided some element satisfies p.
first-found : ∀ {A : Set} (p : A → Bool) (Q : A → Set) as →
  (∀ a → a ∈ as → Q a) → ∀ a₀ → a₀ ∈ as → p a₀ ≡ true →
  ∃[ a ] first p as ≡ just a × Q a × p a ≡ true
first-found p Q (a ∷ as) inv a₀ (here refl) pa₀ with p a in pa
... | true = a , refl , inv a (here refl) , pa
... | false with () ← pa₀
first-found p Q (a ∷ as) inv a₀ (there m) pa₀ with p a in pa
... | true = a , refl , inv a (here refl) , pa
... | false = first-found p Q as (λ b m′ → inv b (there m′)) a₀ m pa₀

positions-bound : ∀ k d e b → (e , b) ∈ positions k d → e < d + k
positions-bound (suc k) d e b (here refl) = ≤-trans (s≤s (m≤m+n d k)) (≤-reflexive (sym (+-suc d k)))
positions-bound (suc k) d e b (there (here refl)) = ≤-trans (s≤s (m≤m+n d k)) (≤-reflexive (sym (+-suc d k)))
positions-bound (suc k) d e b (there (there m)) =
  ≤-trans (positions-bound k (suc d) e b m) (≤-reflexive (sym (+-suc d k)))

positions-complete : ∀ k d e b → d ≤ e → e < d + k → (e , b) ∈ positions k d
positions-complete zero d e b d≤e e< = ⊥-elim (<⇒≱ e< (≤-trans (≤-reflexive (+-identityʳ d)) d≤e))
positions-complete (suc k) d e false d≤e e< with m≤n⇒m<n∨m≡n d≤e
... | inj₂ refl = here refl
... | inj₁ d<e = there (there (positions-complete k (suc d) e false d<e (≤-trans e< (≤-reflexive (+-suc d k)))))
positions-complete (suc k) d e true d≤e e< with m≤n⇒m<n∨m≡n d≤e
... | inj₂ refl = there (here refl)
... | inj₁ d<e = there (there (positions-complete k (suc d) e true d<e (≤-trans e< (≤-reflexive (+-suc d k)))))

T→≡ : ∀ {b} → Data.Bool.Base.T b → b ≡ true
T→≡ {true} _ = refl

test-sound : ∀ a y d b → test a y (d , b) ≡ true →
  weight (ins d b y) % suc (suc (length y)) ≡ a % suc (suc (length y))
test-sound a y d b e = ≡ᵇ⇒≡ _ _ (subst T (sym e) _)
  where open import Data.Bool.Base using (T)

decode-correct : ∀ N a x d → VT N a x → d < length x → decode a (del d x) ≡ just x
decode-correct N a x d (len , wx) d< with
  first-found (test a y) (λ (e , _) → e ≤ length y) (candidates y)
    (λ (e , b) m → ≤-pred (positions-bound _ 0 e b m))
    (d , at d x) (positions-complete _ 0 d (at d x) z≤n (s≤s d≤))
    (T→≡ (≡⇒≡ᵇ _ _ (subst (λ z → weight z % M ≡ a % M) (sym x≡) (subst (λ n → weight x % suc n ≡ a % suc n) N≡ wx))))
  where
  y = del d x
  M = suc (suc (length y))
  x≡ : ins d (at d x) y ≡ x
  x≡ = ins-del d x d<
  N≡ : N ≡ suc (length y)
  N≡ = trans (sym len) (sym (length-del d x d<))
  d≤ : d ≤ length y
  d≤ = ≤-pred (subst (d <_) (sym (length-del d x d<)) d<)
... | (e , b) , found , e≤ , pass = begin
  decode a y                            ≡⟨ cong (Data.Maybe.Base.map (λ (d , b) → ins d b y)) found ⟩
  just (ins e b y)                      ≡⟨ cong just (unique (suc (length y)) a e d b (at d x) y e≤ d≤ vt-found vt-x) ⟩
  just (ins d (at d x) y)               ≡⟨ cong just x≡ ⟩
  just x                                ∎
  where
  import Data.Maybe.Base
  y = del d x
  M = suc (suc (length y))
  x≡ : ins d (at d x) y ≡ x
  x≡ = ins-del d x d<
  N≡ : N ≡ suc (length y)
  N≡ = trans (sym len) (sym (length-del d x d<))
  d≤ : d ≤ length y
  d≤ = ≤-pred (subst (d <_) (sym (length-del d x d<)) d<)
  vt-found : VT (suc (length y)) a (ins e b y)
  vt-found = length-ins e b y , test-sound a y e b pass
  vt-x : VT (suc (length y)) a (ins d (at d x) y)
  vt-x = length-ins d (at d x) y , subst (λ z → weight z % M ≡ a % M) (sym x≡) (subst (λ n → weight x % suc n ≡ a % suc n) N≡ wx)
