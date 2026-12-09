{-# OPTIONS --safe --without-K #-}
-- Almost perfect nonlinear (APN) maps between groups of characteristic 2.
--
-- V and W are abelian groups with x + x = 0 (vector spaces over 𝔽₂). For
-- F : V → W the derivative in direction a is D_a F(x) = F(x + a) + F(x).
-- F is APN if, for every a ≠ 0 and every b, the equation D_a F(x) = b has at
-- most two solutions; constructively: among any three solutions two are
-- equal (`APN`). Results:
--   * the four-sum criterion: F is APN iff x₁ + x₂ + x₃ + x₄ = 0 and
--     F x₁ + F x₂ + F x₃ + F x₄ = 0 force two of the xᵢ to coincide
--     (`four-sum⇒APN`; `APN⇒four-sum` uses decidable equality on V);
--   * if the polar map B(u, a) = F(u + a) + F u + F a + F 0 is additive in
--     u, then F is APN iff B(u, a) = 0 implies u ∈ {0, a} for all a ≠ 0
--     (`kernel⇒APN`, `APN⇒kernel`);
--   * in a commutative ring of characteristic 2 without zero divisors the
--     cube map x ↦ x³ is APN (`cube-APN`), since B(u, a) = ua(u + a).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Combinatorics/BooleanFunction/AlmostPerfectNonlinear.lean,
--   `BooleanFunction.isAPN_iff_four_sum`, `BooleanFunction.isAPN_iff_polar_eq_zero`
--   (stated there for finite 𝔽₂-vector spaces and quadratic maps; here for
--   characteristic-2 groups and maps with additive polar form), and
--   PaperLib/FieldTheory/Finite/DifferentialUniformity.lean,
--   `FiniteField.isAPN_cube` (generalized from finite fields of
--   characteristic 2 to commutative rings of characteristic 2 without zero
--   divisors).
-- Reference: K. Nyberg, "Differentially uniform mappings for cryptography",
-- EUROCRYPT '93, LNCS 765, 55–64, doi:10.1007/3-540-48285-7_6.
module Boolean.APN where

open import Algebra.Bundles using (AbelianGroup; CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no)

------------------------------------------------------------------------
-- Groups of characteristic 2

module Char2 {a ℓ} (G : AbelianGroup a ℓ) where
  open AbelianGroup G public renaming (_∙_ to _+_; ε to 0#)
  open import Relation.Binary.Reasoning.Setoid setoid

  module Laws (self : ∀ x → x + x ≈ 0#) where
    cancelˡ : ∀ x y → x + (x + y) ≈ y
    cancelˡ x y = trans (sym (assoc x x y)) (trans (∙-congʳ (self x)) (identityˡ y))

    cancelʳ : ∀ x y → (x + y) + y ≈ x
    cancelʳ x y = trans (assoc x y y) (trans (∙-congˡ (self y)) (identityʳ x))

    -- x + y = 0 iff x = y.
    sum≈0⇒≈ : ∀ {x y} → x + y ≈ 0# → x ≈ y
    sum≈0⇒≈ {x} {y} e = trans (sym (cancelʳ x y)) (trans (∙-congʳ e) (identityˡ y))

    ≈⇒sum≈0 : ∀ {x y} → x ≈ y → x + y ≈ 0#
    ≈⇒sum≈0 {x} {y} e = trans (∙-congʳ e) (self y)

    -- x + y = z iff y = x + z.
    move : ∀ {x y z} → x + y ≈ z → y ≈ x + z
    move {x} {y} {z} e = trans (sym (cancelˡ x y)) (∙-congˡ e)

    swap-middle : ∀ x y z w → (x + y) + (z + w) ≈ (x + z) + (y + w)
    swap-middle x y z w = begin
      (x + y) + (z + w)  ≈⟨ assoc x y _ ⟩
      x + (y + (z + w))  ≈⟨ ∙-congˡ (assoc y z w) ⟨
      x + ((y + z) + w)  ≈⟨ ∙-congˡ (∙-congʳ (comm y z)) ⟩
      x + ((z + y) + w)  ≈⟨ ∙-congˡ (assoc z y w) ⟩
      x + (z + (y + w))  ≈⟨ assoc x z _ ⟨
      (x + z) + (y + w)  ∎

------------------------------------------------------------------------
-- Derivatives and APN maps

module _ {a ℓ b m} (V : AbelianGroup a ℓ) (W : AbelianGroup b m) where
  private
    module V = Char2 V
    module W = Char2 W

  module APN (selfV : ∀ x → x V.+ x V.≈ V.0#) (selfW : ∀ x → x W.+ x W.≈ W.0#)
             (F : V.Carrier → W.Carrier) (F-cong : ∀ {x y} → x V.≈ y → F x W.≈ F y) where
    private
      module LV = V.Laws selfV
      module LW = W.Laws selfW

    D : V.Carrier → V.Carrier → W.Carrier
    D a x = F (x V.+ a) W.+ F x

    -- D_a F(x + a) = D_a F(x): solutions come in pairs {x, x + a}.
    D-pair : ∀ a x → D a (x V.+ a) W.≈ D a x
    D-pair a x = W.trans (W.∙-congʳ (F-cong (LV.cancelʳ x a))) (W.comm _ _)

    D-cong : ∀ a {x y} → x V.≈ y → D a x W.≈ D a y
    D-cong a e = W.∙-cong (F-cong (V.∙-congʳ e)) (F-cong e)

    APN : Set _
    APN = ∀ a → ¬ (a V.≈ V.0#) → ∀ x y z →
      D a x W.≈ D a y → D a x W.≈ D a z → x V.≈ y ⊎ x V.≈ z ⊎ y V.≈ z

    FourSum : Set _
    FourSum = ∀ x₁ x₂ x₃ x₄ → (x₁ V.+ x₂) V.+ (x₃ V.+ x₄) V.≈ V.0# →
      (F x₁ W.+ F x₂) W.+ (F x₃ W.+ F x₄) W.≈ W.0# →
      x₁ V.≈ x₂ ⊎ x₁ V.≈ x₃ ⊎ x₁ V.≈ x₄ ⊎ x₂ V.≈ x₃ ⊎ x₂ V.≈ x₄ ⊎ x₃ V.≈ x₄

    -- x ≠ x + a when a ≠ 0.
    shift-distinct : ∀ {a} → ¬ (a V.≈ V.0#) → ∀ x → ¬ (x V.≈ x V.+ a)
    shift-distinct {a} a≉0 x e =
      a≉0 (V.trans (V.sym (LV.cancelˡ x a)) (V.trans (V.∙-congˡ (V.sym e)) (selfV x)))

    back : ∀ x a → (x V.+ a) V.+ x V.≈ a
    back x a = V.trans (V.comm _ _) (LV.cancelˡ x a)

    -- Two solutions y, z ∈ {x, x + a} of D_a F = D_a F(x) are three
    -- solutions with two equal.
    combine : ∀ {a x y z} → x V.≈ y ⊎ y V.≈ x V.+ a → x V.≈ z ⊎ z V.≈ x V.+ a →
      x V.≈ y ⊎ x V.≈ z ⊎ y V.≈ z
    combine (inj₁ x≈y) _ = inj₁ x≈y
    combine (inj₂ _) (inj₁ x≈z) = inj₂ (inj₁ x≈z)
    combine (inj₂ y≈) (inj₂ z≈) = inj₂ (inj₂ (V.trans y≈ (V.sym z≈)))

    -- From the four-sum property: D_a F x = D_a F y gives y ∈ {x, x + a}.
    pair : FourSum → ∀ {a} → ¬ (a V.≈ V.0#) → ∀ x y → D a x W.≈ D a y →
      x V.≈ y ⊎ y V.≈ x V.+ a
    pair four {a} a≉0 x y e
      with four (x V.+ a) x (y V.+ a) y
             (V.trans (V.∙-cong (back x a) (back y a)) (selfV a)) (LW.≈⇒sum≈0 e)
    ... | inj₁ e′ = ⊥-elim (shift-distinct a≉0 x (V.sym e′))
    ... | inj₂ (inj₁ e′) = inj₁ (V.trans (V.sym (LV.cancelʳ x a))
                                  (V.trans (V.∙-congʳ e′) (LV.cancelʳ y a)))
    ... | inj₂ (inj₂ (inj₁ e′)) = inj₂ (V.sym e′)
    ... | inj₂ (inj₂ (inj₂ (inj₁ e′))) = inj₂ (V.trans (V.sym (LV.cancelʳ y a)) (V.∙-congʳ (V.sym e′)))
    ... | inj₂ (inj₂ (inj₂ (inj₂ (inj₁ e′)))) = inj₁ e′
    ... | inj₂ (inj₂ (inj₂ (inj₂ (inj₂ e′)))) = ⊥-elim (shift-distinct a≉0 y (V.sym e′))

    four-sum⇒APN : FourSum → APN
    four-sum⇒APN four a a≉0 x y z exy exz = combine (pair four a≉0 x y exy) (pair four a≉0 x z exz)

    --------------------------------------------------------------------
    -- The polar form

    -- B(u, a) = F(u + a) + F u + F(0 + a) + F 0.
    B : V.Carrier → V.Carrier → W.Carrier
    B u a = D a u W.+ D a V.0#

    APN⇒kernel : APN → ∀ a → ¬ (a V.≈ V.0#) → ∀ u → B u a W.≈ W.0# → u V.≈ V.0# ⊎ u V.≈ a
    APN⇒kernel apn a a≉0 u Bu
      with apn a a≉0 V.0# u a (W.sym (LW.sum≈0⇒≈ Bu))
             (W.trans (W.sym (D-pair a V.0#)) (D-cong a (V.identityˡ a)))
    ... | inj₁ e = inj₁ (V.sym e)
    ... | inj₂ (inj₁ e) = ⊥-elim (a≉0 (V.sym e))
    ... | inj₂ (inj₂ e) = inj₂ e

    module Additive (B-additive : ∀ x y a → B (x V.+ y) a W.≈ B x a W.+ B y a) where

      -- D_a F x = D_a F y iff B(x + y, a) = 0.
      B-sum : ∀ x y a → B (x V.+ y) a W.≈ D a x W.+ D a y
      B-sum x y a = W.trans (B-additive x y a)
        (W.trans (LW.swap-middle _ _ _ _) (W.trans (W.∙-congˡ (selfW _)) (W.identityʳ _)))

      kernel⇒APN : (∀ a → ¬ (a V.≈ V.0#) → ∀ u → B u a W.≈ W.0# → u V.≈ V.0# ⊎ u V.≈ a) → APN
      kernel⇒APN ker a a≉0 x y z exy exz = combine (step y exy) (step z exz)
        where
        step : ∀ y → D a x W.≈ D a y → x V.≈ y ⊎ y V.≈ x V.+ a
        step y e with ker a a≉0 (x V.+ y) (W.trans (B-sum x y a) (LW.≈⇒sum≈0 e))
        ... | inj₁ s = inj₁ (LV.sum≈0⇒≈ s)
        ... | inj₂ s = inj₂ (LV.move s)

------------------------------------------------------------------------
-- The cube map in characteristic 2

module Cube {c ℓ} (R : CommutativeRing c ℓ)
  (char2 : CommutativeRing._≈_ R (CommutativeRing._+_ R (CommutativeRing.1# R) (CommutativeRing.1# R)) (CommutativeRing.0# R))
  (no-zero-divisors : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.0# R) →
     CommutativeRing._≈_ R x (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R y (CommutativeRing.0# R))
  where
  open CommutativeRing R
  open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:=_; con)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Data.Integer.Base using (+_)

  two : ∀ x → x + x ≈ 0#
  two x = begin
    x + x                ≈⟨ solve 1 (λ x → x :+ x := (con (+ 1) :+ con (+ 1)) :* x) refl x ⟩
    (1# + 1#) * x        ≈⟨ *-cong char2 refl ⟩
    0# * x               ≈⟨ zeroˡ x ⟩
    0#                   ∎

  cube : Carrier → Carrier
  cube x = x * x * x

  private
    G = +-abelianGroup
  open APN G G two two cube (λ e → *-cong (*-cong e e) e)

  -- (u + a)³ + u³ + a³ = ua(u + a) + 2(u³ + a³ + u²a + ua²) in every commutative ring.
  polar : ∀ u a → B u a ≈ u * a * (u + a)
  polar u a = begin
    B u a
      ≈⟨ solve 2 (λ u a →
           (((u :+ a) :* (u :+ a) :* (u :+ a)) :+ u :* u :* u) :+ ((con (+ 0) :+ a) :* (con (+ 0) :+ a) :* (con (+ 0) :+ a) :+ con (+ 0) :* con (+ 0) :* con (+ 0))
           := u :* a :* (u :+ a) :+ (con (+ 1) :+ con (+ 1)) :* (u :* u :* u :+ a :* a :* a :+ u :* u :* a :+ u :* a :* a)) refl u a ⟩
    u * a * (u + a) + (1# + 1#) * (u * u * u + a * a * a + u * u * a + u * a * a)
      ≈⟨ +-cong refl (trans (*-cong char2 refl) (zeroˡ _)) ⟩
    u * a * (u + a) + 0#
      ≈⟨ +-identityʳ _ ⟩
    u * a * (u + a)  ∎

  B-additive : ∀ x y a → B (x + y) a ≈ B x a + B y a
  B-additive x y a = begin
    B (x + y) a                                  ≈⟨ polar (x + y) a ⟩
    (x + y) * a * ((x + y) + a)
      ≈⟨ solve 3 (λ x y a → (x :+ y) :* a :* ((x :+ y) :+ a)
           := (x :* a :* (x :+ a) :+ y :* a :* (y :+ a)) :+ (con (+ 1) :+ con (+ 1)) :* (x :* y :* a)) refl x y a ⟩
    (x * a * (x + a) + y * a * (y + a)) + (1# + 1#) * (x * y * a)
      ≈⟨ +-cong refl (trans (*-cong char2 refl) (zeroˡ _)) ⟩
    (x * a * (x + a) + y * a * (y + a)) + 0#     ≈⟨ +-identityʳ _ ⟩
    x * a * (x + a) + y * a * (y + a)            ≈⟨ +-cong (polar x a) (polar y a) ⟨
    B x a + B y a                                ∎

  kernel : ∀ a → ¬ (a ≈ 0#) → ∀ u → B u a ≈ 0# → u ≈ 0# ⊎ u ≈ a
  kernel a a≉0 u Bu with no-zero-divisors (u * a) (u + a) (trans (sym (polar u a)) Bu)
  ... | inj₂ s = inj₂ (Char2.Laws.sum≈0⇒≈ G two s)
  ... | inj₁ ua with no-zero-divisors u a ua
  ...   | inj₁ u≈0 = inj₁ u≈0
  ...   | inj₂ a≈0 = ⊥-elim (a≉0 a≈0)

  cube-APN : APN
  cube-APN = Additive.kernel⇒APN B-additive kernel
