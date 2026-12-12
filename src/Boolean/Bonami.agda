{-# OPTIONS --safe --without-K #-}
-- The Bonami lemma: a multilinear polynomial f of degree ≤ d on {±1}ⁿ
-- satisfies E[f⁴] ≤ 9ᵈ·E[f²]², stated without division as
--   2ⁿ·Σ_x f(x)⁴ ≤ 9ᵈ·(Σ_x f(x)²)²                               (`bonami`).
-- Polynomials are given with their degree bound (`Poly n d`): a degree-0
-- polynomial in the last variable s is g(x), and a degree-(d+1) one is
-- g(x) + s·h(x) with deg g ≤ d + 1 and deg h ≤ d. Induction on n uses
-- `Boolean.BonamiStep.step` and Cauchy–Schwarz on the cube
-- (`cauchy-schwarz`, proved by the same induction). Only ℕ-arithmetic on
-- squares |f(x)|² is used; no real analysis.
-- Reference: R. O'Donnell, Analysis of Boolean Functions (2014), §9.1,
-- Bonami Lemma; A. Bonami, Ann. Inst. Fourier 20 (1970).
module Boolean.Bonami where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Boolean.BonamiStep using (fourth-moment; second-moment; square-≤; step)

-- Multilinear polynomials on {±1}ⁿ of degree ≤ d (true ↦ +1, false ↦ −1).
data Poly : ℕ → ℕ → Set where
  const : ∀ {d} → ℤ → Poly 0 d
  low   : ∀ {n} → Poly n 0 → Poly (suc n) 0
  split : ∀ {n d} → Poly n (suc d) → Poly n d → Poly (suc n) (suc d)

eval : ∀ {n d} → Poly n d → Vec Bool n → ℤ
eval (const c) [] = c
eval (low g) (_ ∷ x) = eval g x
eval (split g h) (true ∷ x) = eval g x ℤ.+ eval h x
eval (split g h) (false ∷ x) = eval g x ℤ.- eval h x

-- Σ over the cube.
Σ : ∀ {n} → (Vec Bool n → ℕ) → ℕ
Σ {zero} F = F []
Σ {suc n} F = Σ (λ x → F (true ∷ x)) + Σ (λ x → F (false ∷ x))

sq : ℤ → ℕ
sq z = ∣ z ∣ * ∣ z ∣

S2 S4 : ∀ {n d} → Poly n d → ℕ
S2 f = Σ (λ x → sq (eval f x))
S4 f = Σ (λ x → sq (eval f x) * sq (eval f x))

private
  Σ-cong : ∀ {n} {F G : Vec Bool n → ℕ} → (∀ x → F x ≡ G x) → Σ F ≡ Σ G
  Σ-cong {zero} e = e []
  Σ-cong {suc n} e = cong₂ _+_ (Σ-cong (λ x → e (true ∷ x))) (Σ-cong (λ x → e (false ∷ x)))

  Σ-+ : ∀ {n} (F G : Vec Bool n → ℕ) → Σ (λ x → F x + G x) ≡ Σ F + Σ G
  Σ-+ {zero} F G = refl
  Σ-+ {suc n} F G = trans (cong₂ _+_ (Σ-+ {n} (λ x → F (true ∷ x)) (λ x → G (true ∷ x))) (Σ-+ {n} (λ x → F (false ∷ x)) (λ x → G (false ∷ x))))
    (shuffle (Σ (λ x → F (true ∷ x))) (Σ (λ x → G (true ∷ x))) (Σ (λ x → F (false ∷ x))) (Σ (λ x → G (false ∷ x))))
    where
    shuffle : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
    shuffle = solve-∀

  Σ-* : ∀ {n} k (F : Vec Bool n → ℕ) → Σ (λ x → k * F x) ≡ k * Σ F
  Σ-* {zero} k F = refl
  Σ-* {suc n} k F = trans (cong₂ _+_ (Σ-* {n} k (λ x → F (true ∷ x))) (Σ-* {n} k (λ x → F (false ∷ x)))) (sym (*-distribˡ-+ k (Σ (λ x → F (true ∷ x))) _))

  pos-sq : ∀ z → ℤ.+ sq z ≡ z ℤ.* z
  pos-sq z with ZP.+∣i∣≡i⊎+∣i∣≡-i z
  ... | inj₁ e = trans (ZP.pos-* ∣ z ∣ ∣ z ∣) (cong₂ ℤ._*_ e e)
  ... | inj₂ e = trans (ZP.pos-* ∣ z ∣ ∣ z ∣) (trans (cong₂ ℤ._*_ e e) (negneg z))
    where
    negneg : ∀ z → ℤ.- z ℤ.* ℤ.- z ≡ z ℤ.* z
    negneg = solve
      where open import Data.Integer.Tactic.RingSolver using () renaming (solve-∀ to solve)

  -- The ℤ moment identities, transported to squares in ℕ.
  fourth : ∀ a b → sq (a ℤ.+ b) * sq (a ℤ.+ b) + sq (a ℤ.- b) * sq (a ℤ.- b)
                 ≡ 2 * (sq a * sq a + 6 * (sq a * sq b) + sq b * sq b)
  fourth a b = ZP.+-injective (begin
    ℤ.+ (sq (a ℤ.+ b) * sq (a ℤ.+ b) + sq (a ℤ.- b) * sq (a ℤ.- b))
      ≡⟨ trans (ZP.pos-+ (sq (a ℤ.+ b) * sq (a ℤ.+ b)) (sq (a ℤ.- b) * sq (a ℤ.- b))) (cong₂ ℤ._+_ (ZP.pos-* (sq (a ℤ.+ b)) (sq (a ℤ.+ b))) (ZP.pos-* (sq (a ℤ.- b)) (sq (a ℤ.- b)))) ⟩
    ℤ.+ sq (a ℤ.+ b) ℤ.* ℤ.+ sq (a ℤ.+ b) ℤ.+ ℤ.+ sq (a ℤ.- b) ℤ.* ℤ.+ sq (a ℤ.- b)
      ≡⟨ cong₂ (λ u v → u ℤ.* u ℤ.+ v ℤ.* v) (pos-sq (a ℤ.+ b)) (pos-sq (a ℤ.- b)) ⟩
    _
      ≡⟨ fourth-moment a b ⟩
    ℤ.+ 2 ℤ.* (a ℤ.* a ℤ.* (a ℤ.* a) ℤ.+ ℤ.+ 6 ℤ.* (a ℤ.* a ℤ.* (b ℤ.* b)) ℤ.+ b ℤ.* b ℤ.* (b ℤ.* b))
      ≡⟨ cong₂ (λ u v → ℤ.+ 2 ℤ.* (u ℤ.* u ℤ.+ ℤ.+ 6 ℤ.* (u ℤ.* v) ℤ.+ v ℤ.* v)) (sym (pos-sq a)) (sym (pos-sq b)) ⟩
    ℤ.+ 2 ℤ.* (ℤ.+ sq a ℤ.* ℤ.+ sq a ℤ.+ ℤ.+ 6 ℤ.* (ℤ.+ sq a ℤ.* ℤ.+ sq b) ℤ.+ ℤ.+ sq b ℤ.* ℤ.+ sq b)
      ≡⟨ sym (homR (sq a) (sq b)) ⟩
    ℤ.+ (2 * (sq a * sq a + 6 * (sq a * sq b) + sq b * sq b)) ∎)
    where
    open ≡-Reasoning
    homR : ∀ A B → ℤ.+ (2 * (A * A + 6 * (A * B) + B * B)) ≡ ℤ.+ 2 ℤ.* (ℤ.+ A ℤ.* ℤ.+ A ℤ.+ ℤ.+ 6 ℤ.* (ℤ.+ A ℤ.* ℤ.+ B) ℤ.+ ℤ.+ B ℤ.* ℤ.+ B)
    homR A B = trans (ZP.pos-* 2 (A * A + 6 * (A * B) + B * B)) (cong (ℤ.+ 2 ℤ.*_) (trans (ZP.pos-+ (A * A + 6 * (A * B)) (B * B)) (cong₂ ℤ._+_
      (trans (ZP.pos-+ (A * A) (6 * (A * B))) (cong₂ ℤ._+_ (ZP.pos-* A A) (trans (ZP.pos-* 6 (A * B)) (cong (ℤ.+ 6 ℤ.*_) (ZP.pos-* A B))))) (ZP.pos-* B B))))

  second : ∀ a b → sq (a ℤ.+ b) + sq (a ℤ.- b) ≡ 2 * (sq a + sq b)
  second a b = ZP.+-injective (trans (ZP.pos-+ (sq (a ℤ.+ b)) (sq (a ℤ.- b))) (trans (cong₂ ℤ._+_ (pos-sq (a ℤ.+ b)) (pos-sq (a ℤ.- b)))
    (trans (second-moment a b) (trans (cong₂ (λ u v → ℤ.+ 2 ℤ.* (u ℤ.+ v)) (sym (pos-sq a)) (sym (pos-sq b)))
      (sym (trans (ZP.pos-* 2 (sq a + sq b)) (cong (ℤ.+ 2 ℤ.*_) (ZP.pos-+ (sq a) (sq b)))))))))

  -- t² ≤ u·v ⇒ 2t ≤ u + v.
  am-gm : ∀ t u v → t * t ≤ u * v → 2 * t ≤ u + v
  am-gm t u v h = square-≤ (≤-trans (≤-reflexive (four t)) (≤-trans (*-monoʳ-≤ 4 h)
    (≤-trans (≤-reflexive (split4 u v)) (≤-trans (+-monoˡ-≤ (2 * (u * v)) (P.am-gm u v)) (≤-reflexive (square u v))))))
    where
    import Probability.CauchySchwarz as P
    four : ∀ t → 2 * t * (2 * t) ≡ 4 * (t * t)
    four = solve-∀
    split4 : ∀ u v → 4 * (u * v) ≡ 2 * (u * v) + 2 * (u * v)
    split4 = solve-∀
    square : ∀ u v → u * u + v * v + 2 * (u * v) ≡ (u + v) * (u + v)
    square = solve-∀

-- (Σ a·b)² ≤ (Σ a²)(Σ b²) over the cube.
cauchy-schwarz : ∀ {n} (a b : Vec Bool n → ℕ) →
  Σ (λ x → a x * b x) * Σ (λ x → a x * b x) ≤ Σ (λ x → a x * a x) * Σ (λ x → b x * b x)
cauchy-schwarz {zero} a b = ≤-reflexive (swap (a []) (b []))
  where
  swap : ∀ a b → a * b * (a * b) ≡ a * a * (b * b)
  swap = solve-∀
cauchy-schwarz {suc n} a b = combine X₁ X₂ G₁ G₂ H₁ H₂
    (cauchy-schwarz (λ x → a (true ∷ x)) (λ x → b (true ∷ x)))
    (cauchy-schwarz (λ x → a (false ∷ x)) (λ x → b (false ∷ x)))
  where
  X₁ = Σ (λ x → a (true ∷ x) * b (true ∷ x))
  X₂ = Σ (λ x → a (false ∷ x) * b (false ∷ x))
  G₁ = Σ (λ x → a (true ∷ x) * a (true ∷ x))
  G₂ = Σ (λ x → a (false ∷ x) * a (false ∷ x))
  H₁ = Σ (λ x → b (true ∷ x) * b (true ∷ x))
  H₂ = Σ (λ x → b (false ∷ x) * b (false ∷ x))
  combine : ∀ X₁ X₂ G₁ G₂ H₁ H₂ → X₁ * X₁ ≤ G₁ * H₁ → X₂ * X₂ ≤ G₂ * H₂ →
    (X₁ + X₂) * (X₁ + X₂) ≤ (G₁ + G₂) * (H₁ + H₂)
  combine X₁ X₂ G₁ G₂ H₁ H₂ h₁ h₂ = ≤-trans (≤-reflexive (lhs X₁ X₂))
    (≤-trans (+-mono-≤ (+-mono-≤ h₁ cross) h₂) (≤-reflexive (rhs G₁ G₂ H₁ H₂)))
    where
    lhs : ∀ x y → (x + y) * (x + y) ≡ x * x + 2 * (x * y) + y * y
    lhs = solve-∀
    rhs : ∀ g₁ g₂ h₁ h₂ → g₁ * h₁ + (g₁ * h₂ + g₂ * h₁) + g₂ * h₂ ≡ (g₁ + g₂) * (h₁ + h₂)
    rhs = solve-∀
    regroup : ∀ g₁ g₂ h₁ h₂ → g₁ * h₁ * (g₂ * h₂) ≡ g₁ * h₂ * (g₂ * h₁)
    regroup = solve-∀
    xx : ∀ x y → x * y * (x * y) ≡ x * x * (y * y)
    xx = solve-∀
    cross : 2 * (X₁ * X₂) ≤ G₁ * H₂ + G₂ * H₁
    cross = am-gm (X₁ * X₂) (G₁ * H₂) (G₂ * H₁)
      (≤-trans (≤-reflexive (xx X₁ X₂)) (≤-trans (*-mono-≤ h₁ h₂) (≤-reflexive (regroup G₁ G₂ H₁ H₂))))

private
  one≤ : ∀ d → 1 ≤ 9 ^ d
  one≤ zero = ≤-refl
  one≤ (suc d) = ≤-trans (one≤ d) (m≤n*m (9 ^ d) 9)

  S4-split : ∀ {n d} (g : Poly n (suc d)) (h : Poly n d) →
    S4 (split g h) ≡ 2 * (S4 g + 6 * Σ (λ x → sq (eval g x) * sq (eval h x)) + S4 h)
  S4-split {n} g h =
    trans (sym (Σ-+ {n} (λ x → P x * P x) (λ x → M x * M x)))
    (trans (Σ-cong {n} (λ x → fourth (eval g x) (eval h x)))
    (trans (Σ-* {n} 2 (λ x → Gx x + 6 * Xx x + Hx x))
    (cong (2 *_) (trans (Σ-+ {n} (λ x → Gx x + 6 * Xx x) Hx)
      (cong (_+ S4 h) (trans (Σ-+ {n} Gx (λ x → 6 * Xx x)) (cong (S4 g +_) (Σ-* {n} 6 Xx))))))))
    where
    P = λ x → sq (eval g x ℤ.+ eval h x)
    M = λ x → sq (eval g x ℤ.- eval h x)
    Gx = λ x → sq (eval g x) * sq (eval g x)
    Hx = λ x → sq (eval h x) * sq (eval h x)
    Xx = λ x → sq (eval g x) * sq (eval h x)

  S2-split : ∀ {n d} (g : Poly n (suc d)) (h : Poly n d) → S2 (split g h) ≡ 2 * (S2 g + S2 h)
  S2-split {n} g h =
    trans (sym (Σ-+ {n} (λ x → sq (eval g x ℤ.+ eval h x)) (λ x → sq (eval g x ℤ.- eval h x))))
    (trans (Σ-cong {n} (λ x → second (eval g x) (eval h x)))
    (trans (Σ-* {n} 2 (λ x → sq (eval g x) + sq (eval h x))) (cong (2 *_) (Σ-+ {n} (λ x → sq (eval g x)) (λ x → sq (eval h x))))))

bonami : ∀ {n d} (f : Poly n d) → 2 ^ n * S4 f ≤ 9 ^ d * (S2 f * S2 f)
bonami {d = d} (const c) = *-monoˡ-≤ (sq c * sq c) (one≤ d)
bonami {suc n} (low g) = ≤-trans (≤-reflexive (lhs (2 ^ n) (S4 g))) (≤-trans (*-monoʳ-≤ 4 (bonami g)) (≤-reflexive (rhs (S2 g))))
  where
  lhs : ∀ t s → 2 * t * (s + s) ≡ 4 * (t * s)
  lhs = solve-∀
  rhs : ∀ a → 4 * (1 * (a * a)) ≡ 1 * ((a + a) * (a + a))
  rhs = solve-∀
bonami {suc n} {suc d} (split g h) = begin
  2 * t * S4 (split g h)
    ≡⟨ cong (2 * t *_) (S4-split g h) ⟩
  2 * t * (2 * (G + 6 * X + H))
    ≡⟨ lhs t G X H ⟩
  4 * (t * G + 6 * (t * X) + t * H)
    ≤⟨ *-monoʳ-≤ 4 (step (9 ^ d) (t * G) (t * H) (t * X) A B (bonami g) (bonami h) cs) ⟩
  4 * (9 * 9 ^ d * ((A + B) * (A + B)))
    ≡⟨ rhs (9 ^ d) A B ⟩
  9 * 9 ^ d * (2 * (A + B) * (2 * (A + B)))
    ≡⟨ cong (λ s → 9 * 9 ^ d * (s * s)) (sym (S2-split g h)) ⟩
  9 * 9 ^ d * (S2 (split g h) * S2 (split g h)) ∎
  where
  open ≤-Reasoning
  t = 2 ^ n
  G = S4 g
  H = S4 h
  X = Σ (λ x → sq (eval g x) * sq (eval h x))
  A = S2 g
  B = S2 h
  lhs : ∀ t G X H → 2 * t * (2 * (G + 6 * X + H)) ≡ 4 * (t * G + 6 * (t * X) + t * H)
  lhs = solve-∀
  rhs : ∀ c A B → 4 * (9 * c * ((A + B) * (A + B))) ≡ 9 * c * (2 * (A + B) * (2 * (A + B)))
  rhs = solve-∀
  sc : ∀ t X G H → X * X ≤ G * H → t * X * (t * X) ≤ t * G * (t * H)
  sc t X G H e = ≤-trans (≤-reflexive (l t X)) (≤-trans (*-monoʳ-≤ (t * t) e) (≤-reflexive (r t G H)))
    where
    l : ∀ t X → t * X * (t * X) ≡ t * t * (X * X)
    l = solve-∀
    r : ∀ t G H → t * t * (G * H) ≡ t * G * (t * H)
    r = solve-∀
  cs : t * X * (t * X) ≤ t * G * (t * H)
  cs = sc t X G H (cauchy-schwarz (λ x → sq (eval g x)) (λ x → sq (eval h x)))

private
  -- f(s₁, s₂) = s₁ + s₂ (degree 1): Σf⁴ = 32, Σf² = 8, and 2²·32 ≤ 9·8².
  f : Poly 2 1
  f = split (split (const (ℤ.+ 0)) (const (ℤ.+ 1))) (low (const (ℤ.+ 1)))

  _ : S4 f ≡ 32
  _ = refl
  _ : S2 f ≡ 8
  _ = refl

------------------------------------------------------------------------
-- Degree bounds are monotone: Poly n d embeds in Poly n (d + 1).

zeroP : ∀ {n d} → Poly n d
zeroP {zero} = const (ℤ.+ 0)
zeroP {suc n} {zero} = low zeroP
zeroP {suc n} {suc d} = split zeroP zeroP

raise : ∀ {n d} → Poly n d → Poly n (suc d)
raise (const c) = const c
raise (low g) = split (raise g) zeroP
raise (split g h) = split (raise g) (raise h)

eval-zero : ∀ {n d} (x : Vec Bool n) → eval (zeroP {n} {d}) x ≡ ℤ.+ 0
eval-zero {zero} [] = refl
eval-zero {suc n} {zero} (s ∷ x) = eval-zero x
eval-zero {suc n} {suc d} (true ∷ x) = cong₂ ℤ._+_ (eval-zero x) (eval-zero x)
eval-zero {suc n} {suc d} (false ∷ x) = cong₂ ℤ._-_ (eval-zero x) (eval-zero x)

eval-raise : ∀ {n d} (f : Poly n d) x → eval (raise f) x ≡ eval f x
eval-raise (const c) [] = refl
eval-raise (low g) (true ∷ x) = trans (cong₂ ℤ._+_ (eval-raise g x) (eval-zero x)) (ZP.+-identityʳ _)
eval-raise (low g) (false ∷ x) = trans (cong₂ ℤ._-_ (eval-raise g x) (eval-zero x)) (ZP.+-identityʳ _)
eval-raise (split g h) (true ∷ x) = cong₂ ℤ._+_ (eval-raise g x) (eval-raise h x)
eval-raise (split g h) (false ∷ x) = cong₂ ℤ._-_ (eval-raise g x) (eval-raise h x)

-- Polynomials of degree ≤ d form a ℤ-module: sums and scalar multiples
-- keep the degree bound, and `eval` is linear.
_⊕_ : ∀ {n d} → Poly n d → Poly n d → Poly n d
const a ⊕ const b = const (a ℤ.+ b)
low g ⊕ low g′ = low (g ⊕ g′)
split g h ⊕ split g′ h′ = split (g ⊕ g′) (h ⊕ h′)

scale : ∀ {n d} → ℤ → Poly n d → Poly n d
scale k (const a) = const (k ℤ.* a)
scale k (low g) = low (scale k g)
scale k (split g h) = split (scale k g) (scale k h)

eval-⊕ : ∀ {n d} (f f′ : Poly n d) x → eval (f ⊕ f′) x ≡ eval f x ℤ.+ eval f′ x
eval-⊕ (const a) (const b) [] = refl
eval-⊕ (low g) (low g′) (_ ∷ x) = eval-⊕ g g′ x
eval-⊕ (split g h) (split g′ h′) (true ∷ x) = trans (cong₂ ℤ._+_ (eval-⊕ g g′ x) (eval-⊕ h h′ x)) (shuffle (eval g x) (eval g′ x) (eval h x) (eval h′ x))
  where
  shuffle : ∀ a b c d → (a ℤ.+ b) ℤ.+ (c ℤ.+ d) ≡ (a ℤ.+ c) ℤ.+ (b ℤ.+ d)
  shuffle = solve
    where open import Data.Integer.Tactic.RingSolver using () renaming (solve-∀ to solve)
eval-⊕ (split g h) (split g′ h′) (false ∷ x) = trans (cong₂ ℤ._-_ (eval-⊕ g g′ x) (eval-⊕ h h′ x)) (shuffle (eval g x) (eval g′ x) (eval h x) (eval h′ x))
  where
  shuffle : ∀ a b c d → (a ℤ.+ b) ℤ.- (c ℤ.+ d) ≡ (a ℤ.- c) ℤ.+ (b ℤ.- d)
  shuffle = solve
    where open import Data.Integer.Tactic.RingSolver using () renaming (solve-∀ to solve)

eval-scale : ∀ {n d} k (f : Poly n d) x → eval (scale k f) x ≡ k ℤ.* eval f x
eval-scale k (const a) [] = refl
eval-scale k (low g) (_ ∷ x) = eval-scale k g x
eval-scale k (split g h) (true ∷ x) = trans (cong₂ ℤ._+_ (eval-scale k g x) (eval-scale k h x)) (sym (ZP.*-distribˡ-+ k _ _))
eval-scale k (split g h) (false ∷ x) = trans (cong₂ ℤ._-_ (eval-scale k g x) (eval-scale k h x)) (dist k _ _)
  where
  dist : ∀ k a b → k ℤ.* a ℤ.- k ℤ.* b ≡ k ℤ.* (a ℤ.- b)
  dist = solve
    where open import Data.Integer.Tactic.RingSolver using () renaming (solve-∀ to solve)

------------------------------------------------------------------------
-- Low-degree polynomials have large support:
--   f of degree ≤ d, f ≢ 0  ⟹  2ⁿ ≤ 9ᵈ·#{x : f(x) ≠ 0}            (`support`).
-- Cauchy–Schwarz with the support indicator gives (Σf²)² ≤ Σf⁴·|supp f|,
-- and Bonami gives 2ⁿ·Σf⁴ ≤ 9ᵈ·(Σf²)²; cancel (Σf²)² > 0.
-- Reference: O'Donnell, Analysis of Boolean Functions, §9.1 (Theorem 9.24's
-- small-support consequence of Bonami).

-- 1 if z ≠ 0, else 0.
nz : ℤ → ℕ
nz (ℤ.+ zero) = 0
nz (ℤ.+ suc _) = 1
nz ℤ.-[1+ _ ] = 1

supp : ∀ {n d} → Poly n d → ℕ
supp f = Σ (λ x → nz (eval f x))

private
  sq-nz : ∀ z → sq z * nz z ≡ sq z
  sq-nz (ℤ.+ zero) = refl
  sq-nz (ℤ.+ suc n) = *-identityʳ _
  sq-nz ℤ.-[1+ n ] = *-identityʳ _

  nz² : ∀ z → nz z * nz z ≡ nz z
  nz² (ℤ.+ zero) = refl
  nz² (ℤ.+ suc n) = refl
  nz² ℤ.-[1+ n ] = refl

support : ∀ {n d} (f : Poly n d) → 0 ℕ.< S2 f → 2 ^ n ≤ 9 ^ d * supp f
support {n} {d} f pos = *-cancelʳ-≤ (2 ^ n) (9 ^ d * supp f) (S2 f * S2 f) {{nonzero}} (begin
  2 ^ n * (S2 f * S2 f)
    ≡⟨ cong (2 ^ n *_) (cong₂ _*_ (sym cs-eq) (sym cs-eq)) ⟩
  2 ^ n * (Σ (λ x → sq (eval f x) * nz (eval f x)) * Σ (λ x → sq (eval f x) * nz (eval f x)))
    ≤⟨ *-monoʳ-≤ (2 ^ n) cs ⟩
  2 ^ n * (S4 f * Σ (λ x → nz (eval f x) * nz (eval f x)))
    ≡⟨ cong (λ t → 2 ^ n * (S4 f * t)) (Σ-cong (λ x → nz² (eval f x))) ⟩
  2 ^ n * (S4 f * supp f)
    ≡⟨ sym (*-assoc (2 ^ n) (S4 f) (supp f)) ⟩
  2 ^ n * S4 f * supp f
    ≤⟨ *-monoˡ-≤ (supp f) (bonami f) ⟩
  9 ^ d * (S2 f * S2 f) * supp f
    ≡⟨ arrange (9 ^ d) (S2 f * S2 f) (supp f) ⟩
  9 ^ d * supp f * (S2 f * S2 f) ∎)
  where
  open ≤-Reasoning
  nonzero : ℕ.NonZero (S2 f * S2 f)
  nonzero = ℕ.>-nonZero (*-mono-< pos pos)
  cs-eq : Σ (λ x → sq (eval f x) * nz (eval f x)) ≡ S2 f
  cs-eq = Σ-cong (λ x → sq-nz (eval f x))
  cs = cauchy-schwarz (λ x → sq (eval f x)) (λ x → nz (eval f x))
  arrange : ∀ a b c → a * b * c ≡ a * c * b
  arrange = solve-∀
