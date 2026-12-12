{-# OPTIONS --safe --without-K #-}
-- Orthogonality of Krawtchouk values.
--
-- For x, v ∈ 𝔽₂ⁿ let χ(x, v) = (−1)^{|x ∧ v|}. Then
--   Σ_x χ(x, v)·χ(x, w) = 2ⁿ·[v = w]                          (`characters`),
-- by splitting on the first coordinate: the two halves agree when
-- v₀ = w₀ and cancel otherwise. With signed x B = Σ_{|v| = B} χ(x, v)
-- (`Probability.Krawtchouk.signed`, equal to K(|x|, n − |x|, B) by
-- `Probability.Krawtchouk.character`), expanding the product and summing
-- over x first gives
--   Σ_x signed x j · signed x l = 2ⁿ·C(n, j)·[j = l]          (`orthogonal`),
--   Σ_x K_j(|x|)·K_l(|x|)        = 2ⁿ·C(n, j)·[j = l]          (`krawtchouk-orthogonal`).
-- Grouping x by weight (`by-weight`) gives the classical form
--   Σ_{A ≤ n} C(n, A)·K_j(A)·K_l(A) = 2ⁿ·C(n, j)·[j = l]  (`krawtchouk-orthogonal′`).
-- Reference: MacWilliams–Sloane, *The Theory of Error-Correcting Codes*,
-- 1977, Ch. 5 §7 (orthogonality of Krawtchouk polynomials).
module Combinatorics.KrawtchoukOrthogonality where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_; if_then_else_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Data.Bool.Base using (T)
open import Data.Unit.Base using (tt)
import Data.Nat.Properties as NP
open import Probability.FixedWeight using (Vector; cons; tail; weight; zeros; common; vectors; odd; choose; choose-above; count; fixed-weight-count)
open import Probability.Krawtchouk using (Σ; sgn; signed; K; character)

------------------------------------------------------------------------
-- List sums over ℤ

private
  Σ-++ : ∀ {X : Set} (f : X → ℤ) xs ys → Σ f (xs ++ ys) ≡ Σ f xs + Σ f ys
  Σ-++ f [] ys = sym (ZP.+-identityˡ _)
  Σ-++ f (x ∷ xs) ys = trans (cong (λ t → f x + t) (Σ-++ f xs ys)) (sym (ZP.+-assoc (f x) _ _))

  Σ-map : ∀ {X Y : Set} (f : Y → ℤ) (g : X → Y) xs → Σ f (map g xs) ≡ Σ (λ x → f (g x)) xs
  Σ-map f g [] = refl
  Σ-map f g (x ∷ xs) = cong (λ t → f (g x) + t) (Σ-map f g xs)

  Σ-cong : ∀ {X : Set} {f g : X → ℤ} → (∀ x → f x ≡ g x) → ∀ xs → Σ f xs ≡ Σ g xs
  Σ-cong e [] = refl
  Σ-cong e (x ∷ xs) = cong₂ _+_ (e x) (Σ-cong e xs)

  Σ-+ : ∀ {X : Set} (f g : X → ℤ) xs → Σ (λ x → f x + g x) xs ≡ Σ f xs + Σ g xs
  Σ-+ f g [] = refl
  Σ-+ f g (x ∷ xs) = trans (cong (λ t → f x + g x + t) (Σ-+ f g xs)) (shuffle (f x) (g x) (Σ f xs) (Σ g xs))
    where
    shuffle : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
    shuffle = solve-∀

  Σ-zero : ∀ {X : Set} xs → Σ {X} (λ _ → 0ℤ) xs ≡ 0ℤ
  Σ-zero [] = refl
  Σ-zero (x ∷ xs) = trans (ZP.+-identityˡ _) (Σ-zero xs)

  Σ-mulˡ : ∀ {X : Set} c (f : X → ℤ) xs → Σ (λ x → c * f x) xs ≡ c * Σ f xs
  Σ-mulˡ c f [] = sym (ZP.*-zeroʳ c)
  Σ-mulˡ c f (x ∷ xs) = trans (cong (λ t → c * f x + t) (Σ-mulˡ c f xs)) (sym (ZP.*-distribˡ-+ c (f x) _))

  Σ-mulʳ : ∀ {X : Set} c (f : X → ℤ) xs → Σ (λ x → f x * c) xs ≡ Σ f xs * c
  Σ-mulʳ c f xs = trans (Σ-cong (λ x → ZP.*-comm (f x) c) xs) (trans (Σ-mulˡ c f xs) (ZP.*-comm c _))

  Σ-swap : ∀ {X Y : Set} (f : X → Y → ℤ) xs ys → Σ (λ x → Σ (f x) ys) xs ≡ Σ (λ y → Σ (λ x → f x y) xs) ys
  Σ-swap f [] ys = sym (Σ-zero ys)
  Σ-swap f (x ∷ xs) ys = trans (cong (λ t → Σ (f x) ys + t) (Σ-swap f xs ys)) (sym (Σ-+ (f x) _ ys))

  Σ-split : ∀ {n} (f : Vector (suc n) → ℤ) →
    Σ f (vectors (suc n)) ≡ Σ (λ u → f (cons false u)) (vectors n) + Σ (λ u → f (cons true u)) (vectors n)
  Σ-split {n} f = trans (Σ-++ f (map (cons false) (vectors n)) _)
    (cong₂ _+_ (Σ-map f (cons false) (vectors n)) (Σ-map f (cons true) (vectors n)))

------------------------------------------------------------------------
-- Characters

χ : ∀ {n} → Vector n → Vector n → ℤ
χ x v = sgn (odd (common x v))

-- [v = w], coordinatewise.
δ : ∀ {n} → Vector n → Vector n → ℤ
δ {zero} v w = 1ℤ
δ {suc n} v w = (if v Fin.zero xor w Fin.zero then 0ℤ else 1ℤ) * δ (tail v) (tail w)

private
  ι : Bool → ℕ
  ι b = if b then 1 else 0

  sgn-suc : ∀ k → sgn (odd (suc k)) ≡ - sgn (odd k)
  sgn-suc k with odd k
  ... | true = refl
  ... | false = refl

  -- χ(1·u, v) = (−1)^{v₀}·χ(u, tail v).
  χ-true : ∀ {n} (u : Vector n) (v : Vector (suc n)) → χ (cons true u) v ≡ sgn (v Fin.zero) * χ u (tail v)
  χ-true u v with v Fin.zero
  ... | true = trans (sgn-suc (common u (tail v))) (sym (ZP.-1*i≡-i _))
  ... | false = sym (ZP.*-identityˡ _)

  sgn² : ∀ a b → 1ℤ + sgn a * sgn b ≡ + 2 * (if a xor b then 0ℤ else 1ℤ)
  sgn² false false = refl
  sgn² false true = refl
  sgn² true false = refl
  sgn² true true = refl

characters : ∀ {n} (v w : Vector n) → Σ (λ x → χ x v * χ x w) (vectors n) ≡ + (2 ℕ.^ n) * δ v w
characters {zero} v w = refl
characters {suc n} v w = begin
  Σ (λ x → χ x v * χ x w) (vectors (suc n))
    ≡⟨ Σ-split (λ x → χ x v * χ x w) ⟩
  Σ (λ u → χ u (tail v) * χ u (tail w)) (vectors n) + Σ (λ u → χ (cons true u) v * χ (cons true u) w) (vectors n)
    ≡⟨ cong (λ t → Σ (λ u → χ u (tail v) * χ u (tail w)) (vectors n) + t)
         (trans (Σ-cong (λ u → trans (cong₂ _*_ (χ-true u v) (χ-true u w)) (swap4 (sgn (v Fin.zero)) _ (sgn (w Fin.zero)) _)) (vectors n))
                (Σ-mulˡ (sgn (v Fin.zero) * sgn (w Fin.zero)) _ (vectors n))) ⟩
  S + s * S
    ≡⟨ sym (one+ s S) ⟩
  (1ℤ + s) * S
    ≡⟨ cong₂ _*_ (sgn² (v Fin.zero) (w Fin.zero)) (characters (tail v) (tail w)) ⟩
  + 2 * e * (+ (2 ℕ.^ n) * δ (tail v) (tail w))
    ≡⟨ regroup (+ 2) e (+ (2 ℕ.^ n)) (δ (tail v) (tail w)) ⟩
  + 2 * + (2 ℕ.^ n) * (e * δ (tail v) (tail w))
    ≡⟨ cong (_* (e * δ (tail v) (tail w))) (sym (ZP.pos-* 2 (2 ℕ.^ n))) ⟩
  + (2 ℕ.^ suc n) * δ v w ∎
  where
  open ≡-Reasoning
  S : ℤ
  S = Σ (λ u → χ u (tail v) * χ u (tail w)) (vectors n)
  s e : ℤ
  s = sgn (v Fin.zero) * sgn (w Fin.zero)
  e = if v Fin.zero xor w Fin.zero then 0ℤ else 1ℤ
  swap4 : ∀ a b c d → a * b * (c * d) ≡ a * c * (b * d)
  swap4 = solve-∀
  one+ : ∀ s S → (1ℤ + s) * S ≡ S + s * S
  one+ = solve-∀
  regroup : ∀ a b c d → a * b * (c * d) ≡ a * c * (b * d)
  regroup = solve-∀

-- Sifting: Σ_w [v = w]·h(|w|) = h(|v|).
sift : ∀ {n} (v : Vector n) (h : ℕ → ℤ) → Σ (λ w → δ v w * h (weight w)) (vectors n) ≡ h (weight v)
sift {zero} v h = trans (cong (_+ 0ℤ) (ZP.*-identityˡ (h 0))) (ZP.+-identityʳ (h 0))
sift {suc n} v h = trans (Σ-split (λ w → δ v w * h (weight w))) (pick (v Fin.zero) refl)
  where
  term : Bool → Vector n → ℤ
  term b u = (if v Fin.zero xor b then 0ℤ else 1ℤ) * δ (tail v) u * h (ι b ℕ.+ weight u)
  kill : ∀ b → v Fin.zero xor b ≡ true → Σ (term b) (vectors n) ≡ 0ℤ
  kill b ne = trans (Σ-cong (λ u → cong (λ t → (if t then 0ℤ else 1ℤ) * δ (tail v) u * h (ι b ℕ.+ weight u)) ne) (vectors n))
    (Σ-zero (vectors n))
  keep : ∀ b → v Fin.zero xor b ≡ false → v Fin.zero ≡ b → Σ (term b) (vectors n) ≡ h (weight v)
  keep b eq refl = trans (Σ-cong (λ u → trans (cong (λ t → (if t then 0ℤ else 1ℤ) * δ (tail v) u * h (ι b ℕ.+ weight u)) eq)
      (cong (_* h (ι b ℕ.+ weight u)) (ZP.*-identityˡ (δ (tail v) u)))) (vectors n))
    (sift (tail v) (λ k → h (ι b ℕ.+ k)))
  pick : ∀ b → v Fin.zero ≡ b → Σ (term false) (vectors n) + Σ (term true) (vectors n) ≡ h (weight v)
  pick false p = trans (cong₂ _+_ (keep false (cong (_xor false) p) p) (kill true (cong (_xor true) p))) (ZP.+-identityʳ _)
  pick true p = trans (cong₂ _+_ (kill false (cong (_xor false) p)) (keep true (cong (_xor true) p) p)) (ZP.+-identityˡ _)

------------------------------------------------------------------------
-- Orthogonality

private
  at : ℕ → ℕ → ℤ
  at j k = if k ≡ᵇ j then 1ℤ else 0ℤ

  if-mul : ∀ (b : Bool) x → (if b then x else 0ℤ) ≡ (if b then 1ℤ else 0ℤ) * x
  if-mul true x = sym (ZP.*-identityˡ x)
  if-mul false x = sym (ZP.*-zeroˡ x)

  count-Σ : ∀ {X : Set} (p : X → Bool) xs → + count p xs ≡ Σ (λ x → if p x then 1ℤ else 0ℤ) xs
  count-Σ p [] = refl
  count-Σ p (x ∷ xs) with p x
  ... | true = trans (ZP.pos-+ 1 (count p xs)) (cong (λ t → 1ℤ + t) (count-Σ p xs))
  ... | false = trans (count-Σ p xs) (sym (ZP.+-identityˡ _))

  both : ∀ j l k → (at j (k)) * (at l (k)) ≡ (at j (k)) * (if j ≡ᵇ l then 1ℤ else 0ℤ)
  both j l k with k ≡ᵇ j in kj
  ... | false = trans (ZP.*-zeroˡ (at l k)) (sym (ZP.*-zeroˡ (if j ≡ᵇ l then 1ℤ else 0ℤ)))
  ... | true rewrite NP.≡ᵇ⇒≡ k j (subst T (sym kj) tt) = refl

  signed-ind : ∀ {n} (x : Vector n) j → signed x j ≡ Σ (λ v → (at j (weight v)) * χ x v) (vectors n)
  signed-ind {n} x j = Σ-cong (λ v → if-mul (weight v ≡ᵇ j) (χ x v)) (vectors n)

orthogonal : ∀ {n} j l → Σ (λ x → signed x j * signed x l) (vectors n) ≡
  + (2 ℕ.^ n) * (+ choose n j * (if j ≡ᵇ l then 1ℤ else 0ℤ))
orthogonal {n} j l = begin
  Σ (λ x → signed x j * signed x l) V
    ≡⟨ Σ-cong (λ x → trans (cong₂ _*_ (signed-ind x j) (signed-ind x l)) (expand x)) V ⟩
  Σ (λ x → Σ (λ v → Σ (λ w → F x v w) V) V) V
    ≡⟨ Σ-swap (λ x v → Σ (λ w → F x v w) V) V V ⟩
  Σ (λ v → Σ (λ x → Σ (λ w → F x v w) V) V) V
    ≡⟨ Σ-cong (λ v → Σ-swap (λ x w → F x v w) V V) V ⟩
  Σ (λ v → Σ (λ w → Σ (λ x → F x v w) V) V) V
    ≡⟨ Σ-cong (λ v → Σ-cong (λ w → inner v w) V) V ⟩
  Σ (λ v → Σ (λ w → (+ (2 ℕ.^ n) * (at j (weight v))) * (δ v w * (at l (weight w)))) V) V
    ≡⟨ Σ-cong (λ v → trans (Σ-mulˡ (+ (2 ℕ.^ n) * (at j (weight v))) (λ w → δ v w * (at l (weight w))) V)
         (cong (+ (2 ℕ.^ n) * (at j (weight v)) *_) (sift v (λ k → (at l (k)))))) V ⟩
  Σ (λ v → + (2 ℕ.^ n) * (at j (weight v)) * (at l (weight v))) V
    ≡⟨ Σ-cong (λ v → trans (ZP.*-assoc (+ (2 ℕ.^ n)) _ _) (cong (+ (2 ℕ.^ n) *_)
         (trans (both j l (weight v)) (ZP.*-comm (at j (weight v)) e)))) V ⟩
  Σ (λ v → + (2 ℕ.^ n) * (e * (at j (weight v)))) V
    ≡⟨ trans (Σ-mulˡ (+ (2 ℕ.^ n)) _ V) (cong (+ (2 ℕ.^ n) *_) (Σ-mulˡ e _ V)) ⟩
  + (2 ℕ.^ n) * (e * Σ (λ v → (at j (weight v))) V)
    ≡⟨ cong (λ t → + (2 ℕ.^ n) * (e * t)) (trans (sym (count-Σ (λ v → weight v ≡ᵇ j) V)) (cong +_ (fixed-weight-count n j))) ⟩
  + (2 ℕ.^ n) * (e * + choose n j)
    ≡⟨ cong (+ (2 ℕ.^ n) *_) (ZP.*-comm e _) ⟩
  + (2 ℕ.^ n) * (+ choose n j * e) ∎
  where
  open ≡-Reasoning
  V = vectors n
  e : ℤ
  e = if j ≡ᵇ l then 1ℤ else 0ℤ
  F : Vector n → Vector n → Vector n → ℤ
  F x v w = (at j (weight v)) * χ x v * ((at l (weight w)) * χ x w)
  expand : ∀ x → Σ (λ v → (at j (weight v)) * χ x v) V * Σ (λ w → (at l (weight w)) * χ x w) V
               ≡ Σ (λ v → Σ (λ w → F x v w) V) V
  expand x = trans (sym (Σ-mulʳ _ (λ v → (at j (weight v)) * χ x v) V))
    (Σ-cong (λ v → sym (Σ-mulˡ ((at j (weight v)) * χ x v) (λ w → (at l (weight w)) * χ x w) V)) V)
  inner : ∀ v w → Σ (λ x → F x v w) V ≡ (+ (2 ℕ.^ n) * (at j (weight v))) * (δ v w * (at l (weight w)))
  inner v w = begin
    Σ (λ x → F x v w) V
      ≡⟨ Σ-cong (λ x → swap4 (at j (weight v)) (χ x v) (at l (weight w)) (χ x w)) V ⟩
    Σ (λ x → (at j (weight v)) * (at l (weight w)) * (χ x v * χ x w)) V
      ≡⟨ Σ-mulˡ ((at j (weight v)) * (at l (weight w))) _ V ⟩
    (at j (weight v)) * (at l (weight w)) * Σ (λ x → χ x v * χ x w) V
      ≡⟨ cong ((at j (weight v)) * (at l (weight w)) *_) (characters v w) ⟩
    (at j (weight v)) * (at l (weight w)) * (+ (2 ℕ.^ n) * δ v w)
      ≡⟨ arrange (at j (weight v)) (at l (weight w)) (+ (2 ℕ.^ n)) (δ v w) ⟩
    (+ (2 ℕ.^ n) * (at j (weight v))) * (δ v w * (at l (weight w))) ∎
    where
    swap4 : ∀ a b c d → a * b * (c * d) ≡ a * c * (b * d)
    swap4 = solve-∀
    arrange : ∀ a b c d → a * b * (c * d) ≡ c * a * (d * b)
    arrange = solve-∀

-- The same identity for the Krawtchouk values K_j(|x|).
krawtchouk-orthogonal : ∀ {n} j l →
  Σ (λ x → K (weight x) (zeros x) j * K (weight x) (zeros x) l) (vectors n) ≡
  + (2 ℕ.^ n) * (+ choose n j * (if j ≡ᵇ l then 1ℤ else 0ℤ))
krawtchouk-orthogonal {n} j l =
  trans (Σ-cong (λ x → sym (cong₂ _*_ (character x j) (character x l))) (vectors n)) (orthogonal j l)

------------------------------------------------------------------------
-- Grouping by weight

-- Σ_{A ≤ m} f A.
up : ℕ → (ℕ → ℤ) → ℤ
up zero f = f 0
up (suc m) f = up m f + f (suc m)

private
  up-cong : ∀ m {f g : ℕ → ℤ} → (∀ A → f A ≡ g A) → up m f ≡ up m g
  up-cong zero e = e 0
  up-cong (suc m) e = cong₂ _+_ (up-cong m e) (e (suc m))

  up-+ : ∀ m (f g : ℕ → ℤ) → up m (λ A → f A + g A) ≡ up m f + up m g
  up-+ zero f g = refl
  up-+ (suc m) f g = trans (cong (λ t → t + (f (suc m) + g (suc m))) (up-+ m f g)) (shuffle (up m f) (up m g) _ _)
    where
    shuffle : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
    shuffle = solve-∀

  up-shift : ∀ m (f : ℕ → ℤ) → up (suc m) f ≡ f 0 + up m (λ A → f (suc A))
  up-shift zero f = refl
  up-shift (suc m) f = trans (cong (λ t → t + f (suc (suc m))) (up-shift m f)) (ZP.+-assoc (f 0) _ _)

  choose-over : ∀ n → choose n (suc n) ≡ 0
  choose-over n = choose-above n (suc n) (NP.n<1+n n)

-- Σ_x h(|x|) = Σ_{A ≤ n} C(n, A)·h(A).
by-weight : ∀ n (h : ℕ → ℤ) → Σ (λ x → h (weight x)) (vectors n) ≡ up n (λ A → + choose n A * h A)
by-weight zero h = trans (ZP.+-identityʳ (h 0)) (sym (ZP.*-identityˡ (h 0)))
by-weight (suc n) h = begin
  Σ (λ x → h (weight x)) (vectors (suc n))
    ≡⟨ Σ-split {n} (λ x → h (weight x)) ⟩
  Σ (λ u → h (weight u)) (vectors n) + Σ (λ u → h (suc (weight u))) (vectors n)
    ≡⟨ cong₂ _+_ (by-weight n h) (by-weight n (λ A → h (suc A))) ⟩
  up n (λ A → c A * h A) + up n (λ A → c A * h (suc A))
    ≡⟨ cong (_+ up n (λ A → c A * h (suc A))) (trans (sym (ZP.+-identityʳ (up n (λ A → c A * h A))))
         (trans (cong (λ t → up n (λ A → c A * h A) + t) (sym (top))) (up-shift n (λ A → c A * h A)))) ⟩
  c 0 * h 0 + up n (λ A → c (suc A) * h (suc A)) + up n (λ A → c A * h (suc A))
    ≡⟨ ZP.+-assoc (c 0 * h 0) _ _ ⟩
  c 0 * h 0 + (up n (λ A → c (suc A) * h (suc A)) + up n (λ A → c A * h (suc A)))
    ≡⟨ cong (λ t → c 0 * h 0 + t) (trans (sym (up-+ n _ _)) (up-cong n pascal)) ⟩
  + choose (suc n) 0 * h 0 + up n (λ A → + choose (suc n) (suc A) * h (suc A))
    ≡⟨ sym (up-shift n (λ A → + choose (suc n) A * h A)) ⟩
  up (suc n) (λ A → + choose (suc n) A * h A) ∎
  where
  open ≡-Reasoning
  c : ℕ → ℤ
  c A = + choose n A
  top : c (suc n) * h (suc n) ≡ 0ℤ
  top = trans (cong (λ k → + k * h (suc n)) (choose-over n)) (ZP.*-zeroˡ (h (suc n)))
  pascal : ∀ A → c (suc A) * h (suc A) + c A * h (suc A) ≡ + choose (suc n) (suc A) * h (suc A)
  pascal A = trans (sym (ZP.*-distribʳ-+ (h (suc A)) (c (suc A)) (c A)))
    (cong (_* h (suc A)) (trans (sym (ZP.pos-+ (choose n (suc A)) (choose n A))) (cong +_ (NP.+-comm (choose n (suc A)) _))))

-- Classical form: Σ_{A ≤ n} C(n, A)·K_j(A)·K_l(A) = 2ⁿ·C(n, j)·[j = l].
krawtchouk-orthogonal′ : ∀ n j l →
  up n (λ A → + choose n A * (K A (n ℕ.∸ A) j * K A (n ℕ.∸ A) l)) ≡
  + (2 ℕ.^ n) * (+ choose n j * (if j ≡ᵇ l then 1ℤ else 0ℤ))
krawtchouk-orthogonal′ n j l = trans (sym (by-weight n (λ A → K A (n ℕ.∸ A) j * K A (n ℕ.∸ A) l)))
  (trans (Σ-cong (λ x → cong (λ z → K (weight x) z j * K (weight x) z l) (sym (zeros-∸ x))) (vectors n))
    (krawtchouk-orthogonal j l))
  where
  zeros-∸ : ∀ {n} (x : Vector n) → zeros x ≡ n ℕ.∸ weight x
  zeros-∸ {n} x = sym (trans (cong (ℕ._∸ weight x) (sym (weight+zeros x))) (NP.m+n∸m≡n (weight x) (zeros x)))
    where
    weight+zeros : ∀ {n} (x : Vector n) → weight x ℕ.+ zeros x ≡ n
    weight+zeros {zero} x = refl
    weight+zeros {suc n} x with x Fin.zero
    ... | true = cong suc (weight+zeros (λ i → x (Fin.suc i)))
    ... | false = trans (NP.+-suc _ _) (cong suc (weight+zeros (λ i → x (Fin.suc i))))
