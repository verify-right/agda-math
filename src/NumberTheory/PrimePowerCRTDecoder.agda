{-# OPTIONS --safe --without-K #-}
-- Certified integer decoder for the prime-power CRT map over ℤ.
--
-- Given residues y at level e (`NumberTheory.PrimePowerCRT`), `decode`
-- returns either w ∈ ℤ^(p^e) with level-e CRT(w) = y, or a proof that no
-- integer w exists. The algorithm is Mahatab–Sampath, arXiv:1401.7696v3,
-- Lemma 2.5 read backwards: for y = (b, y′),
--   1. decode y′ to s (otherwise no solution: s = Σxᵢ + z would be one);
--   2. t = s − Σbᵢ; if p divides every coordinate of t, put z = t/p and
--      xᵢ = bᵢ + z;
--   3. otherwise no solution, because any solution has t = p·z.
-- Step 3 uses injectivity of the CRT map (`injective`), which follows from
-- the diagonal form: s = Σbᵢ + p·z determines z, as p·z = p·w ⇒ z = w in ℤ.
-- Divisibility is decided by `Data.Integer.Divisibility.Signed._∣?_`; no
-- division lemma is needed. No Smith form or rational inverse is used.
open import Data.Nat.Base using (ℕ)
module NumberTheory.PrimePowerCRTDecoder (k : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; _∣?_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Data.Vec.Base using (Vec; []; _∷_; map; zipWith; replicate)
import Data.Vec.Properties as VP
open import Data.Vec.Relation.Unary.All using (All; []; _∷_; all?)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; cong; cong₂; sym; trans; subst)
import Algebra.Bundles
import Algebra.PrimePowerBlock as PPB
open import Algebra.Properties.Group (Algebra.Bundles.AbelianGroup.group ℤP.+-0-abelianGroup) using () renaming (∙-cancelˡ to +-cancelˡ)
open import NumberTheory.PrimePowerCRT ℤP.+-0-abelianGroup k public

p : ℕ
p = suc k

-- The CRT map at level e.
crt : ∀ e → Vec ℤ (N e) → Res e
crt e = CRTLevel.crt (level e)

------------------------------------------------------------------------
-- Integer vectors.

infixl 6 _⊕_
_⊕_ : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec ℤ n
_⊕_ = zipWith ℤ._+_

⊖ : ∀ {n} → Vec ℤ n → Vec ℤ n
⊖ = map (λ a → ℤ.- a)

-- p·z in the block group, as used by `Algebra.PrimePowerBlock`.
scale : ∀ e → Vec ℤ (N e) → Vec ℤ (N e)
scale e = PPB.times (V (N e)) (H e) p

sum : ∀ e {m} → Vec (Vec ℤ (N e)) m → Vec ℤ (N e)
sum e = PPB.sum (V (N e)) (H e)

private
  pw≡ : ∀ {n} {u v : Vec ℤ n} → PW.Pointwise _≡_ u v → u ≡ v
  pw≡ = PW.Pointwise-≡⇒≡

  pw²≡ : ∀ {n m} {us vs : Vec (Vec ℤ n) m} → PW.Pointwise (PW.Pointwise _≡_) us vs → us ≡ vs
  pw²≡ e = PW.Pointwise-≡⇒≡ (PW.map PW.Pointwise-≡⇒≡ e)

  ∷-inj : ∀ {n} {a b : ℤ} {u v : Vec ℤ n} → a ∷ u ≡ b ∷ v → a ≡ b × u ≡ v
  ∷-inj refl = refl , refl

  times-map : ∀ e m (z : Vec ℤ (N e)) → PPB.times (V (N e)) (H e) m z ≡ map (λ a → + m ℤ.* a) z
  times-map e zero z = zeros z
    where zeros : ∀ {n} (z : Vec ℤ n) → replicate n (+ 0) ≡ map (λ a → + 0 ℤ.* a) z
          zeros [] = refl
          zeros (a ∷ z) = cong₂ _∷_ (sym (ℤP.*-zeroˡ a)) (zeros z)
  times-map e (suc m) z = trans (cong (z ⊕_) (times-map e m z)) (go z)
    where
    go : ∀ {n} (z : Vec ℤ n) → z ⊕ map (λ a → + m ℤ.* a) z ≡ map (λ a → + suc m ℤ.* a) z
    go [] = refl
    go (a ∷ z) = cong₂ _∷_ (sym (ℤP.suc-* (+ m) a)) (go z)

  map-cancel : ∀ {n} (u v : Vec ℤ n) → map (λ a → + p ℤ.* a) u ≡ map (λ a → + p ℤ.* a) v → u ≡ v
  map-cancel [] [] _ = refl
  map-cancel (a ∷ u) (b ∷ v) eq =
    let e₁ , e₂ = ∷-inj eq in cong₂ _∷_ (ℤP.*-cancelˡ-≡ (+ p) a b e₁) (map-cancel u v e₂)

  scale-injective : ∀ e {u v : Vec ℤ (N e)} → scale e u ≡ scale e v → u ≡ v
  scale-injective e {u} {v} eq = map-cancel u v (trans (sym (times-map e p u)) (trans eq (times-map e p v)))

  cancel : ∀ {n} (c : Vec ℤ n) {a b} → c ⊕ a ≡ c ⊕ b → a ≡ b
  cancel [] {[]} {[]} _ = refl
  cancel (x ∷ c) {a ∷ as} {b ∷ bs} eq =
    let e₁ , e₂ = ∷-inj eq in cong₂ _∷_ (+-cancelˡ x a b e₁) (cancel c e₂)

  -- c + (s − c) = s
  sub-add : ∀ {n} (c s : Vec ℤ n) → c ⊕ (s ⊕ ⊖ c) ≡ s
  sub-add [] [] = refl
  sub-add (x ∷ c) (y ∷ s) = cong₂ _∷_
    (trans (cong (λ a → x ℤ.+ a) (ℤP.+-comm y (ℤ.- x))) (trans (sym (ℤP.+-assoc x (ℤ.- x) y))
      (trans (cong (λ a → a ℤ.+ y) (ℤP.+-inverseʳ x)) (ℤP.+-identityˡ y))))
    (sub-add c s)

  -- (c + a) − c = a
  add-sub : ∀ {n} (c a : Vec ℤ n) → (c ⊕ a) ⊕ ⊖ c ≡ a
  add-sub [] [] = refl
  add-sub (x ∷ c) (y ∷ a) = cong₂ _∷_
    (trans (cong (λ a → a ℤ.+ ℤ.- x) (ℤP.+-comm x y)) (trans (ℤP.+-assoc y x (ℤ.- x))
      (trans (cong (λ a → y ℤ.+ a) (ℤP.+-inverseʳ x)) (ℤP.+-identityʳ y))))
    (add-sub c a)

-- Divisibility of every coordinate by p.
Divisible : ∀ {n} → Vec ℤ n → Set
Divisible = All (+ p ∣_)

private
  quotients : ∀ {n} {t : Vec ℤ n} → Divisible t → Vec ℤ n
  quotients [] = []
  quotients (divides q _ ∷ ds) = q ∷ quotients ds

  quotients-scale : ∀ e {t : Vec ℤ (N e)} (d : Divisible t) → scale e (quotients d) ≡ t
  quotients-scale e d = trans (times-map e p (quotients d)) (go d)
    where
    go : ∀ {n} {t : Vec ℤ n} (d : Divisible t) → map (λ a → + p ℤ.* a) (quotients d) ≡ t
    go [] = refl
    go (divides q eq ∷ ds) = cong₂ _∷_ (sym (trans eq (ℤP.*-comm q (+ p)))) (go ds)

  scale-divisible : ∀ e (z : Vec ℤ (N e)) → Divisible (scale e z)
  scale-divisible e z = subst Divisible (sym (times-map e p z)) (go z)
    where
    go : ∀ {n} (z : Vec ℤ n) → Divisible (map (λ a → + p ℤ.* a) z)
    go [] = []
    go (a ∷ z) = divides a (ℤP.*-comm (+ p) a) ∷ go z

------------------------------------------------------------------------
-- Injectivity of the CRT map.

module _ (e : ℕ) where
  private module S = Step (level e)

  -- xᵢ = (xᵢ − z) + z
  unshift-blocks : ∀ (xs : Vec (Vec ℤ (N e)) k) z → xs ≡ map (λ x → x ⊕ z) (map (λ x → x ⊕ ⊖ z) xs)
  unshift-blocks xs z = sym (pw²≡ (proj₁ (S.shift-shift⁻¹ (xs , z))))

  -- Σ(bᵢ + z) + z = Σbᵢ + p·z
  shifted-sum : ∀ (bs : Vec (Vec ℤ (N e)) k) z → sum e (map (λ x → x ⊕ z) bs) ⊕ z ≡ sum e bs ⊕ scale e z
  shifted-sum bs z = pw≡ (S.sum-shift bs z)

-- Different inputs have different residues.
injective : ∀ e {u v : Vec ℤ (N e)} → crt e u ≡ crt e v → u ≡ v
injective zero eq = eq
injective (suc e) {u} {v} eq =
  trans (sym (flatten-unflatten u)) (trans (cong flatten UV) (flatten-unflatten v))
  where
  xs = proj₁ (unflatten u); z = proj₂ (unflatten u)
  ys = proj₁ (unflatten v); w = proj₂ (unflatten v)
  bs = map (λ x → x ⊕ ⊖ z) xs
  e₁ : bs ≡ map (λ x → x ⊕ ⊖ w) ys
  e₁ = cong proj₁ eq
  e₂ : sum e xs ⊕ z ≡ sum e ys ⊕ w
  e₂ = injective e (cong proj₂ eq)
  xs≡ : xs ≡ map (λ x → x ⊕ z) bs
  xs≡ = unshift-blocks e xs z
  ys≡ : ys ≡ map (λ x → x ⊕ w) bs
  ys≡ = trans (unshift-blocks e ys w) (cong (map (λ x → x ⊕ w)) (sym e₁))
  z≡w : z ≡ w
  z≡w = scale-injective e (cancel (sum e bs)
    (trans (sym (shifted-sum e bs z)) (trans (cong (λ as → sum e as ⊕ z) (sym xs≡))
    (trans e₂ (trans (cong (λ as → sum e as ⊕ w) ys≡) (shifted-sum e bs w))))))
  UV : unflatten u ≡ unflatten v
  UV = cong₂ _,_ (trans xs≡ (trans (cong (λ c → map (λ x → x ⊕ c) bs) z≡w) (sym ys≡))) z≡w

------------------------------------------------------------------------
-- The decoder.

-- An integer preimage of y.
Solution : ∀ e → Res e → Set
Solution e y = Σ[ w ∈ Vec ℤ (N e) ] crt e w ≡ y

private
  -- Step 2–3, given a preimage s of the lower residues.
  top : ∀ e (bs : Vec (Vec ℤ (N e)) k) y s → crt e s ≡ y →
        Dec (Divisible (s ⊕ ⊖ (sum e bs))) → Dec (Solution (suc e) (bs , y))
  top e bs y s As (yes d) = yes (flatten (S.shift (bs , q)) , proof)
    where
    module S = Step (level e)
    q = quotients d
    proof : crt (suc e) (flatten (S.shift (bs , q))) ≡ (bs , y)
    proof = trans (cong S.crt (unflatten-flatten (S.shift (bs , q)))) (cong₂ _,_
      (pw²≡ (proj₁ (S.shift⁻¹-shift (bs , q))))
      (trans (cong (crt e) (trans (shifted-sum e bs q)
        (trans (cong (sum e bs ⊕_) (quotients-scale e d)) (sub-add (sum e bs) s)))) As))
  top e bs y s As (no ¬d) = no obstruction
    where
    obstruction : ¬ Solution (suc e) (bs , y)
    obstruction (w , eq) = ¬d (subst Divisible t≡ (scale-divisible e z))
      where
      xs = proj₁ (unflatten w); z = proj₂ (unflatten w)
      s≡ : sum e xs ⊕ z ≡ s
      s≡ = injective e (trans (cong proj₂ eq) (sym As))
      xs≡ : xs ≡ map (λ x → x ⊕ z) bs
      xs≡ = trans (unshift-blocks e xs z) (cong (map (λ x → x ⊕ z)) (cong proj₁ eq))
      s′ : s ≡ sum e bs ⊕ scale e z
      s′ = trans (sym s≡) (trans (cong (λ as → sum e as ⊕ z) xs≡) (shifted-sum e bs z))
      t≡ : scale e z ≡ s ⊕ ⊖ (sum e bs)
      t≡ = sym (trans (cong (_⊕ ⊖ (sum e bs)) s′) (add-sub (sum e bs) (scale e z)))

  -- Step 1: no preimage of the lower residues means no preimage at all.
  lower : ∀ e (bs : Vec (Vec ℤ (N e)) k) y → Dec (Solution e y) → Dec (Solution (suc e) (bs , y))
  lower e bs y (no ¬s) = no λ (w , eq) → ¬s (sum e (proj₁ (unflatten w)) ⊕ proj₂ (unflatten w) , cong proj₂ eq)
  lower e bs y (yes (s , As)) = top e bs y s As (all? (λ a → + p ∣? a) (s ⊕ ⊖ (sum e bs)))

-- Reconstruction (yes) or a proof that no integer preimage exists (no).
decode : ∀ e (y : Res e) → Dec (Solution e y)
decode zero y = yes (y , refl)
decode (suc e) (bs , y) = lower e bs y (decode e y)
