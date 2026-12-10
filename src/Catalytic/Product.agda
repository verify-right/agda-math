{-# OPTIONS --safe --without-K #-}
-- Ben-Or–Cleve multiplication of transparently computed values.
--
-- Let Pg compute g into register a and Ph compute h into register b, with
-- o, a, b distinct. The program
--   Pg ; rₒ −= r_a r_b ; Ph ; rₒ += r_a r_b ; Pg⁻¹ ; rₒ −= r_a r_b ; Ph⁻¹ ; rₒ += r_a r_b
-- computes g·h into o (`computes-mul`). With A, B the initial contents of
-- registers a, b, it adds to rₒ
--   −(A + g)B + (A + g)(B + h) − A(B + h) + AB = g h,
-- and restores a and b. Iterating gives polynomial-size programs with
-- three working registers for arithmetic formulas.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Computability/Complexity/Catalytic/Multiplication.lean,
--   `PaperLib.Computability.Catalytic.Program.mulCompile`,
--   `Program.Computes.mulCompile`, `Program.length_mulCompile` (direct ports).
-- Reference: M. Ben-Or, R. Cleve, SIAM J. Comput. 21 (1992), 54–58, §2.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (DecidableEquality)
module Catalytic.Product {c ℓ} (R : CommutativeRing c ℓ)
  {r} {ρ : Set r} (_≟_ : DecidableEquality ρ) {i′} (ι : Set i′) where

open CommutativeRing R
open import Catalytic.Registers R _≟_ ι
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; [_]; length)
open import Data.List.Properties using (length-++)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Data.Product.Base using (_×_; _,_)
open import Level using (_⊔_)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

module _ {o a b : ρ} (o≢a : ¬ o P.≡ a) (o≢b : ¬ o P.≡ b) (a≢b : ¬ a P.≡ b) where

  mul : Program → Program → Program
  mul Pg Ph = Pg ++ subAB ∷ Ph ++ addAB ∷ inv Pg ++ subAB ∷ inv Ph ++ [ addAB ]
    where
    subAB = addMul o neg a b o≢a o≢b
    addAB = addMul o pos a b o≢a o≢b

  -- σ agrees with τ except that rₒ, r_a, r_b are shifted by u, v, w.
  record Shifted (τ σ : State) (u v w : Carrier) : Set (r ⊔ ℓ) where
    field
      at-o : σ o ≈ τ o + u
      at-a : σ a ≈ τ a + v
      at-b : σ b ≈ τ b + w
      else : ∀ j → ¬ j P.≡ o → ¬ j P.≡ a → ¬ j P.≡ b → σ j ≈ τ j
  open Shifted

  private
    a≢o : ¬ a P.≡ o
    a≢o = o≢a ∘ P.sym
    b≢o : ¬ b P.≡ o
    b≢o = o≢b ∘ P.sym
    b≢a : ¬ b P.≡ a
    b≢a = a≢b ∘ P.sym

    shift : ∀ t u d → (t + u) + d ≈ t + (u + d)
    shift t u d = +-assoc t u d

    initial : ∀ τ → Shifted τ τ 0# 0# 0#
    initial τ = record
      { at-o = sym (+-identityʳ _) ; at-a = sym (+-identityʳ _) ; at-b = sym (+-identityʳ _)
      ; else = λ _ _ _ _ → refl }

    step-a : ∀ {P g x τ σ u v w} → Computes P a g → Shifted τ σ u v w →
      Shifted τ (exec x σ P) u (v + g x) w
    step-a {P} {g} {x} {τ} {σ} comp sh = record
      { at-o = trans (comp x σ o) (trans (upd-there σ (g x) o≢a) (at-o sh))
      ; at-a = trans (comp x σ a) (trans (upd-here σ a (g x)) (trans (+-congʳ (at-a sh)) (shift _ _ _)))
      ; at-b = trans (comp x σ b) (trans (upd-there σ (g x) b≢a) (at-b sh))
      ; else = λ j j≢o j≢a j≢b → trans (comp x σ j) (trans (upd-there σ (g x) j≢a) (else sh j j≢o j≢a j≢b)) }

    step-b : ∀ {P h x τ σ u v w} → Computes P b h → Shifted τ σ u v w →
      Shifted τ (exec x σ P) u v (w + h x)
    step-b {P} {h} {x} {τ} {σ} comp sh = record
      { at-o = trans (comp x σ o) (trans (upd-there σ (h x) o≢b) (at-o sh))
      ; at-a = trans (comp x σ a) (trans (upd-there σ (h x) a≢b) (at-a sh))
      ; at-b = trans (comp x σ b) (trans (upd-here σ b (h x)) (trans (+-congʳ (at-b sh)) (shift _ _ _)))
      ; else = λ j j≢o j≢a j≢b → trans (comp x σ j) (trans (upd-there σ (h x) j≢b) (else sh j j≢o j≢a j≢b)) }

    step-o : ∀ s {x τ σ u v w} → Shifted τ σ u v w →
      Shifted τ (exec₁ x σ (addMul o s a b o≢a o≢b)) (u + sval s * ((τ a + v) * (τ b + w))) v w
    step-o s {x} {τ} {σ} sh = record
      { at-o = trans (upd-here σ o _) (trans (+-cong (at-o sh) (*-congˡ (*-cong (at-a sh) (at-b sh)))) (shift _ _ _))
      ; at-a = trans (upd-there σ _ a≢o) (at-a sh)
      ; at-b = trans (upd-there σ _ b≢o) (at-b sh)
      ; else = λ j j≢o j≢a j≢b → trans (upd-there σ _ j≢o) (else sh j j≢o j≢a j≢b) }

    finish : ∀ {τ σ u v w U} → Shifted τ σ u v w → u ≈ U → v ≈ 0# → w ≈ 0# → σ ≋ (τ [ o += U ])
    finish {τ} {σ} {U = U} sh u≈ v≈ w≈ j with j ≟ o | j ≟ a | j ≟ b
    ... | yes P.refl | _ | _ = trans (at-o sh) (+-congˡ u≈)
    ... | no j≢o | yes P.refl | _ = trans (at-a sh) (trans (+-congˡ v≈) (+-identityʳ _))
    ... | no j≢o | no _ | yes P.refl = trans (at-b sh) (trans (+-congˡ w≈) (+-identityʳ _))
    ... | no j≢o | no j≢a | no j≢b = else sh j j≢o j≢a j≢b

  computes-mul : ∀ {Pg Ph g h} → Computes Pg a g → Computes Ph b h →
    Computes (mul Pg Ph) o (λ x → g x * h x)
  computes-mul {Pg} {Ph} {g} {h} cg ch x τ j = begin
    exec x τ (mul Pg Ph) j  ≡⟨ P.cong (λ σ → σ j) unfold ⟩
    s₈ j                     ≈⟨ finish sh₈ total (cancel (g x)) (cancel (h x)) j ⟩
    (τ [ o += g x * h x ]) j  ∎
    where
    subAB = addMul o neg a b o≢a o≢b
    addAB = addMul o pos a b o≢a o≢b
    s₁ = exec x τ Pg
    s₂ = exec₁ x s₁ subAB
    s₃ = exec x s₂ Ph
    s₄ = exec₁ x s₃ addAB
    s₅ = exec x s₄ (inv Pg)
    s₆ = exec₁ x s₅ subAB
    s₇ = exec x s₆ (inv Ph)
    s₈ = exec₁ x s₇ addAB
    cancel : ∀ t → (0# + t) + - t ≈ 0#
    cancel t = trans (+-congʳ (+-identityˡ t)) (-‿inverseʳ t)
    unfold : exec x τ (mul Pg Ph) P.≡ s₈
    unfold = P.trans (exec-++ x τ Pg _) (P.trans (exec-++ x s₂ Ph _)
               (P.trans (exec-++ x s₄ (inv Pg) _) (exec-++ x s₆ (inv Ph) [ addAB ])))
    sh₈ = step-o pos {x} (step-b {inv Ph} {x = x} (computes-inv {Ph} ch) (step-o neg {x} (step-a {inv Pg} {x = x} (computes-inv {Pg} cg)
            (step-o pos {x} (step-b {Ph} {x = x} ch (step-o neg {x} (step-a {Pg} {x = x} cg (initial τ))))))))
    total = solve 4 (λ A B g h →
      con (+ 0) :+ (:- con (+ 1)) :* ((A :+ (con (+ 0) :+ g)) :* (B :+ con (+ 0)))
        :+ con (+ 1) :* ((A :+ (con (+ 0) :+ g)) :* (B :+ (con (+ 0) :+ h)))
        :+ (:- con (+ 1)) :* ((A :+ ((con (+ 0) :+ g) :+ (:- g))) :* (B :+ (con (+ 0) :+ h)))
        :+ con (+ 1) :* ((A :+ ((con (+ 0) :+ g) :+ (:- g))) :* (B :+ ((con (+ 0) :+ h) :+ (:- h))))
      := g :* h) refl (τ a) (τ b) (g x) (h x)


  length-mul : ∀ Pg Ph → length (mul Pg Ph) P.≡ 2 *ℕ length Pg +ℕ 2 *ℕ length Ph +ℕ 4
  length-mul Pg Ph =
    P.trans (length-++ Pg)
    (P.trans (P.cong (λ t → length Pg +ℕ suc t) (length-++ Ph))
    (P.trans (P.cong (λ t → length Pg +ℕ suc (length Ph +ℕ suc t)) (length-++ (inv Pg)))
    (P.trans (P.cong (λ t → length Pg +ℕ suc (length Ph +ℕ suc (length (inv Pg) +ℕ suc t))) (length-++ (inv Ph)))
    (P.trans (P.cong₂ (λ p q → length Pg +ℕ suc (length Ph +ℕ suc (p +ℕ suc (q +ℕ 1)))) (length-inv Pg) (length-inv Ph))
      (arith (length Pg) (length Ph))))))
    where
    arith : ∀ m n → m +ℕ suc (n +ℕ suc (m +ℕ suc (n +ℕ 1))) P.≡ 2 *ℕ m +ℕ 2 *ℕ n +ℕ 4
    arith = solve-∀
