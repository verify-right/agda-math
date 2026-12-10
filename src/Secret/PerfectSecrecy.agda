{-# OPTIONS --safe --without-K #-}
-- Shannon's key-length bound and the one-time pad.
--
-- An encryption scheme on finite message and key sets has decryption
-- dec k (enc k m) = m. If messages have full support, perfect secrecy
-- implies its possibilistic core: whenever c = enc k m occurs, every other
-- message m′ also encrypts to c under some key (`Indistinguishable`).
-- Results:
--   * possibilistic perfect secrecy forces |K| ≥ |M| (`key-bound`);
--     decryption alone forces |C| ≥ |M| (`ciphertext-bound`);
--   * the one-time pad k ∙ m over a group has, for every m and c, exactly
--     one key k = c ∙ m⁻¹ (`otp-correct`, `otp-unique`); so a uniform key gives
--     a uniform ciphertext for every message, which is perfect secrecy.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Cryptography/ShannonShamirUniversalHash/
--   ShannonPerfectSecrecyShamirLeftoverHash.lean,
--   `shannonPerfectSecrecy_keyCard_ge_msgCard`, `hasPerfectSecrecy_groupOTP`
--   (constructive counterpart: the possibilistic consequence of perfect
--   secrecy replaces the PMF hypothesis; the bijection statement replaces
--   the uniform-distribution statement).
-- Reference: C. E. Shannon, "Communication theory of secrecy systems",
-- Bell System Tech. J. 28 (1949), 656–715, Theorem 6; J. Katz, Y. Lindell,
-- Introduction to Modern Cryptography, 3rd ed., Theorems 2.10 and 2.12.
module Secret.PerfectSecrecy where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (injective⇒≤)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; module ≡-Reasoning)
open import Algebra.Bundles using (Group)

module Scheme {nm nk : ℕ} {c} {C : Set c}
  (enc : Fin nk → Fin nm → C) (dec : Fin nk → C → Fin nm)
  (correct : ∀ k m → dec k (enc k m) ≡ m) where

  -- Every occurring ciphertext is reachable from every message.
  Indistinguishable : Set c
  Indistinguishable = ∀ k m m′ → Σ (Fin nk) λ k′ → enc k′ m′ ≡ enc k m

  -- Fix a ciphertext c₀ = enc k₀ m₀. Each message m has a key sending m
  -- to c₀, and decryption shows this assignment is injective.
  key-bound : Indistinguishable → Fin nk → Fin nm → nm ≤ nk
  key-bound secret k₀ m₀ = injective⇒≤ injective
    where
    key : Fin nm → Fin nk
    key m = proj₁ (secret k₀ m₀ m)

    injective : ∀ {m m′} → key m ≡ key m′ → m ≡ m′
    injective {m} {m′} same = begin
      m                            ≡⟨ correct (key m) m ⟨
      dec (key m) (enc (key m) m)  ≡⟨ cong (dec (key m)) (trans (proj₂ (secret k₀ m₀ m)) (sym (proj₂ (secret k₀ m₀ m′)))) ⟩
      dec (key m) (enc (key m′) m′) ≡⟨ cong (λ k → dec k (enc (key m′) m′)) same ⟩
      dec (key m′) (enc (key m′) m′) ≡⟨ correct (key m′) m′ ⟩
      m′                           ∎
      where open ≡-Reasoning

-- With finitely many ciphertexts, decryption alone gives |C| ≥ |M|.
ciphertext-bound : ∀ {nm nk nc} (enc : Fin nk → Fin nm → Fin nc) (dec : Fin nk → Fin nc → Fin nm) →
  (∀ k m → dec k (enc k m) ≡ m) → Fin nk → nm ≤ nc
ciphertext-bound enc dec correct k = injective⇒≤ λ {m} {m′} e →
  trans (sym (correct k m)) (trans (cong (dec k) e) (correct k m′))

------------------------------------------------------------------------
-- The one-time pad over a group

module OneTimePad {a ℓ} (G : Group a ℓ) where
  open Group G
  open import Relation.Binary.Reasoning.Setoid setoid

  -- The unique key encrypting m to c.
  otp-key : Carrier → Carrier → Carrier
  otp-key m c = c ∙ m ⁻¹

  otp-correct : ∀ m c → otp-key m c ∙ m ≈ c
  otp-correct m c = begin
    (c ∙ m ⁻¹) ∙ m  ≈⟨ assoc c (m ⁻¹) m ⟩
    c ∙ (m ⁻¹ ∙ m)  ≈⟨ ∙-congˡ (inverseˡ m) ⟩
    c ∙ ε           ≈⟨ identityʳ c ⟩
    c               ∎

  otp-unique : ∀ m c k → k ∙ m ≈ c → k ≈ otp-key m c
  otp-unique m c k e = begin
    k               ≈⟨ identityʳ k ⟨
    k ∙ ε           ≈⟨ ∙-congˡ (inverseʳ m) ⟨
    k ∙ (m ∙ m ⁻¹)  ≈⟨ assoc k m (m ⁻¹) ⟨
    (k ∙ m) ∙ m ⁻¹  ≈⟨ ∙-congʳ e ⟩
    c ∙ m ⁻¹        ∎
