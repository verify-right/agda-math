{-# OPTIONS --safe --without-K #-}
-- The converse of Kraft's inequality, by pairing the longest words.
--
-- Describe the wanted lengths by counts ds = [c_L, c_{L−1}, …, c_0]
-- (c_l words of length l; `lengths`). If the Kraft sum
--   weight ds = Σ_l c_l · 2^(L − l) ≤ 2^L,
-- there is a binary prefix code with exactly these lengths
-- (`kraft-converse`). Construction, by induction on L: pair up the c_L
-- longest requests into h = ⌈c_L / 2⌉ requests of length L − 1. The new
-- profile still satisfies Kraft's inequality, since 2h ≤ c_L + 1 and both
-- sides are integers. Build its code recursively, then replace each of the
-- h words w by w0 and w1 (only w0 for the last one when c_L is odd).
-- Extending incomparable words keeps them incomparable (`extend`), and w0, w1
-- are incomparable (`siblings`). `Codes.Kraft.kraft` is the forward direction.
-- Reference: L. G. Kraft, MS thesis, MIT (1949); T. M. Cover,
-- J. A. Thomas, Elements of Information Theory, 2nd ed., Theorem 5.2.1
-- (converse part; their proof assigns codewords in order of length).
module Codes.KraftConverse where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; replicate; splitAt)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++; map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
open import Codes.Kraft using (Word; Prefix; Incomparable; PrefixCode)

------------------------------------------------------------------------
-- Length profiles

-- lengths L [c_L, …, c_0] lists c_L copies of L, then c_{L−1} copies of L − 1, ….
lengths : ∀ L → Vec ℕ (suc L) → List ℕ
lengths′ : ∀ L → Vec ℕ L → List ℕ
lengths L (d ∷ ds) = replicate d L ++ lengths′ L ds
lengths′ zero [] = []
lengths′ (suc L) ds = lengths L ds

weight : ∀ L → Vec ℕ (suc L) → ℕ
weight′ : ∀ L → Vec ℕ L → ℕ
weight L (d ∷ ds) = d + 2 * weight′ L ds
weight′ zero [] = 0
weight′ (suc L) ds = weight L ds

-- ⌈d / 2⌉.
half : ℕ → ℕ
half zero = 0
half (suc zero) = 1
half (suc (suc d)) = suc (half d)

private
  half-≤ : ∀ d → 2 * half d ≤ suc d
  half-≤ zero = z≤n
  half-≤ (suc zero) = ≤-refl
  half-≤ (suc (suc d)) = subst (_≤ suc (suc (suc d))) (sym (cong suc (+-suc (half d) (half d + 0))))
    (s≤s (s≤s (half-≤ d)))

------------------------------------------------------------------------
-- Prefix facts

private
  snoc-prefix : ∀ (u v : Word) b s → u ++ s ≡ v ++ b ∷ [] → Prefix u v ⊎ u ≡ v ++ b ∷ []
  snoc-prefix [] v b s e = inj₁ (v , refl)
  snoc-prefix (x ∷ u) [] b s e with u | s | e
  ... | [] | [] | refl = inj₂ refl
  ... | [] | _ ∷ _ | ()
  ... | _ ∷ _ | _ | ()
  snoc-prefix (x ∷ u) (y ∷ v) b s e with snoc-prefix u v b s (proj₂ (∷-inj e))
    where ∷-inj : ∀ {a c : Bool} {p q : Word} → a ∷ p ≡ c ∷ q → a ≡ c × p ≡ q
          ∷-inj refl = refl , refl
  ... | inj₁ (t , p) = inj₁ (t , cong₂ _∷_ (head-eq e) p)
    where head-eq : ∀ {a c : Bool} {p q : Word} → a ∷ p ≡ c ∷ q → a ≡ c
          head-eq refl = refl
  ... | inj₂ p = inj₂ (cong₂ _∷_ (head-eq e) p)
    where head-eq : ∀ {a c : Bool} {p q : Word} → a ∷ p ≡ c ∷ q → a ≡ c
          head-eq refl = refl

  shorten : ∀ (u w : Word) b → Prefix (u ++ b ∷ []) w → Prefix u w
  shorten u w b (s , e) = b ∷ s , trans (sym (++-assoc u (b ∷ []) s)) e

  flip : ∀ {u v} → Incomparable u v → Incomparable v u
  flip (p , q) = q , p

-- u, v incomparable ⇒ u, vb incomparable.
extend : ∀ {u v : Word} b → Incomparable u v → Incomparable u (v ++ b ∷ [])
extend {u} {v} b (¬uv , ¬vu) = no-up , λ p → ¬vu (shorten v u b p)
  where
  no-up : ¬ Prefix u (v ++ b ∷ [])
  no-up (s , e) with snoc-prefix u v b s e
  ... | inj₁ p = ¬uv p
  ... | inj₂ refl = ¬vu (b ∷ [] , refl)

private
  extend₂ : ∀ {u v : Word} a b → Incomparable u v → Incomparable (u ++ a ∷ []) (v ++ b ∷ [])
  extend₂ a b inc = flip (extend a (flip (extend b inc)))

  same-length : ∀ (u s w : Word) → u ++ s ≡ w → length u ≡ length w → s ≡ []
  same-length u [] w e l = refl
  same-length u (x ∷ s) w refl l = ⊥-elim (<-irrefl (sym l′) (subst (length u <_) (sym (length-++ u)) (m<m+n (length u) (s≤s z≤n))))
    where l′ : length (u ++ x ∷ s) ≡ length u
          l′ = sym l

  last-differs : ∀ (v : Word) → v ++ false ∷ [] ≡ v ++ true ∷ [] → ⊥
  last-differs [] ()
  last-differs (x ∷ v) e = last-differs v (tail-eq e)
    where tail-eq : ∀ {a c : Bool} {p q : Word} → a ∷ p ≡ c ∷ q → p ≡ q
          tail-eq refl = refl


  equal-length : ∀ (v : Word) a b → length (v ++ a ∷ []) ≡ length (v ++ b ∷ [])
  equal-length v a b = trans (length-++ v) (sym (length-++ v))

-- w0 and w1 are incomparable.
siblings : ∀ (v : Word) → Incomparable (v ++ false ∷ []) (v ++ true ∷ [])
siblings v = up , down
  where
  up : ¬ Prefix (v ++ false ∷ []) (v ++ true ∷ [])
  up (s , e) with same-length (v ++ false ∷ []) s _ e (equal-length v false true)
  ... | refl = last-differs v (trans (sym (++-identityʳ _)) e)
  down : ¬ Prefix (v ++ true ∷ []) (v ++ false ∷ [])
  down (s , e) with same-length (v ++ true ∷ []) s _ e (equal-length v true false)
  ... | refl = last-differs v (sym (trans (sym (++-identityʳ _)) e))

------------------------------------------------------------------------
-- Splitting the h shortened words into d words

ext : ℕ → List Word → List Word
ext zero V = []
ext (suc zero) [] = []
ext (suc zero) (v ∷ V) = (v ++ false ∷ []) ∷ []
ext (suc (suc d)) [] = []
ext (suc (suc d)) (v ∷ V) = (v ++ false ∷ []) ∷ (v ++ true ∷ []) ∷ ext d V

private
  ext-lengths : ∀ L d (V : List Word) → map length V ≡ replicate (half d) L → map length (ext d V) ≡ replicate d (suc L)
  ext-lengths L zero V e = refl
  ext-lengths L (suc zero) (v ∷ []) e = cong (_∷ []) (trans (length-++ v) (trans (+-comm (length v) 1) (cong suc (head-eq e))))
    where head-eq : ∀ {a c : ℕ} {p q : List ℕ} → a ∷ p ≡ c ∷ q → a ≡ c
          head-eq refl = refl
  ext-lengths L (suc (suc d)) (v ∷ V) e =
    cong₂ _∷_ one (cong₂ _∷_ one (ext-lengths L d V (tail-eq e)))
    where
    head-eq : ∀ {a c : ℕ} {p q : List ℕ} → a ∷ p ≡ c ∷ q → a ≡ c
    head-eq refl = refl
    tail-eq : ∀ {a c : ℕ} {p q : List ℕ} → a ∷ p ≡ c ∷ q → p ≡ q
    tail-eq refl = refl
    one : ∀ {b} → length (v ++ b ∷ []) ≡ suc L
    one = trans (length-++ v) (trans (+-comm (length v) 1) (cong suc (head-eq e)))

  -- Every word of ext d V extends a word of V.
  ext-all : ∀ {P : Word → Set} → (∀ {v} b → P v → P (v ++ b ∷ [])) → ∀ d V → All P V → All P (ext d V)
  ext-all f zero V ps = []
  ext-all f (suc zero) [] [] = []
  ext-all f (suc zero) (v ∷ V) (p ∷ ps) = f false p ∷ []
  ext-all f (suc (suc d)) [] [] = []
  ext-all f (suc (suc d)) (v ∷ V) (p ∷ ps) = f false p ∷ f true p ∷ ext-all f d V ps

  ext-code : ∀ d V → PrefixCode V → PrefixCode (ext d V)
  ext-code zero V _ = []
  ext-code (suc zero) [] _ = []
  ext-code (suc zero) (v ∷ V) _ = [] ∷ []
  ext-code (suc (suc d)) [] _ = []
  ext-code (suc (suc d)) (v ∷ V) (ps ∷ code) =
    (siblings v ∷ ext-all (λ b inc → extend b inc) d V (All.map (λ inc → flip (extend false (flip inc))) ps))
    ∷ ext-all (λ b inc → extend b inc) d V (All.map (λ inc → flip (extend true (flip inc))) ps)
    ∷ ext-code d V code

  -- AllPairs over a concatenation.
  pairs-++⁻ : ∀ {R : Word → Word → Set} xs {ys} → AllPairs R (xs ++ ys) →
    AllPairs R xs × AllPairs R ys × All (λ x → All (R x) ys) xs
  pairs-++⁻ [] p = [] , p , []
  pairs-++⁻ (x ∷ xs) (px ∷ p) with pairs-++⁻ xs p
  ... | a , b , c = (All.++⁻ˡ xs px ∷ a) , b , (All.++⁻ʳ xs px ∷ c)
    where import Data.List.Relation.Unary.All.Properties as All

  pairs-++⁺ : ∀ {R : Word → Word → Set} {xs ys} →
    AllPairs R xs → AllPairs R ys → All (λ x → All (R x) ys) xs → AllPairs R (xs ++ ys)
  pairs-++⁺ [] q [] = q
  pairs-++⁺ (px ∷ p) q (c ∷ cs) = AP.++⁺ px c ∷ pairs-++⁺ p q cs
    where import Data.List.Relation.Unary.All.Properties as AP

------------------------------------------------------------------------
-- The construction

private
  -- ⌈d/2⌉ + e + 2w ≤ 2^L from d + 2(e + 2w) ≤ 2·2^L.
  budget : ∀ d e w N → d + 2 * (e + 2 * w) ≤ 2 * N → half d + e + 2 * w ≤ N
  budget d e w N le = halve (≤-trans lhs (s≤s le))
    where
    halve : ∀ {X N} → 2 * X ≤ suc (2 * N) → X ≤ N
    halve {X} {N} h with ≤-<-connex X N
    ... | inj₁ ok = ok
    ... | inj₂ N<X = ⊥-elim (<-irrefl refl (≤-trans (s≤s (subst (_≤ 2 * X) (cong suc (+-suc N (N + 0))) (*-monoʳ-≤ 2 N<X))) (s≤s h)))
    lhs : 2 * (half d + e + 2 * w) ≤ suc d + 2 * (e + 2 * w)
    lhs = subst (_≤ suc d + 2 * (e + 2 * w)) (sym (trans (*-distribˡ-+ 2 (half d + e) (2 * w))
            (cong (_+ 2 * (2 * w)) (*-distribˡ-+ 2 (half d) e))))
          (subst (2 * half d + 2 * e + 2 * (2 * w) ≤_) (shape d e w) (+-monoˡ-≤ _ (+-monoˡ-≤ _ (half-≤ d))))
      where
      shape : ∀ d e w → suc d + 2 * e + 2 * (2 * w) ≡ suc d + 2 * (e + 2 * w)
      shape d e w = trans (+-assoc (suc d) (2 * e) _) (cong (suc d +_) (sym (*-distribˡ-+ 2 e (2 * w))))

  replicate-++ : ∀ {A : Set} (a b : ℕ) (x : A) → replicate (a + b) x ≡ replicate a x ++ replicate b x
  replicate-++ zero b x = refl
  replicate-++ (suc a) b x = cong (x ∷_) (replicate-++ a b x)

  split-lengths : ∀ (h : ℕ) (C : List Word) (rest : List ℕ) {L} → map length C ≡ replicate h L ++ rest →
    ∃ λ V → ∃ λ R → C ≡ V ++ R × map length V ≡ replicate h L × map length R ≡ rest
  split-lengths zero C rest e = [] , C , refl , refl , e
  split-lengths (suc h) [] rest ()
  split-lengths (suc h) (c ∷ C) rest e with split-lengths h C rest (tail-eq e)
    where tail-eq : ∀ {a c : ℕ} {p q : List ℕ} → a ∷ p ≡ c ∷ q → p ≡ q
          tail-eq refl = refl
  ... | V , R , refl , eV , eR = c ∷ V , R , refl , cong₂ _∷_ (head-eq e) eV , eR
    where head-eq : ∀ {a c : ℕ} {p q : List ℕ} → a ∷ p ≡ c ∷ q → a ≡ c
          head-eq refl = refl

kraft-converse : ∀ L (ds : Vec ℕ (suc L)) → weight L ds ≤ 2 ^ L →
  ∃ λ C → PrefixCode C × map length C ≡ lengths L ds
kraft-converse zero (zero ∷ []) _ = [] , [] , refl
kraft-converse zero (suc zero ∷ []) _ = [] ∷ [] , [] ∷ [] , refl
kraft-converse zero (suc (suc d) ∷ []) (s≤s ())
kraft-converse (suc L) (d ∷ e ∷ ds) le
  with kraft-converse L (half d + e ∷ ds) (budget d e (weight′ L ds) (2 ^ L) le)
... | C , code , lens
  with split-lengths (half d) C (replicate e L ++ lengths′ L ds)
         (trans lens (trans (cong (_++ lengths′ L ds) (replicate-++ (half d) e L)) (++-assoc (replicate (half d) L) _ _)))
... | V , R , refl , eV , eR with pairs-++⁻ V code
... | pV , pR , cross =
  ext d V ++ R ,
  pairs-++⁺ (ext-code d V pV) pR
    (ext-all (λ b rs → All.map (λ inc → flip (extend b (flip inc))) rs) d V cross) ,
  trans (map-++ length (ext d V) R) (cong₂ _++_ (ext-lengths L d V eV) eR)
