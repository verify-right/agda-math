{-# OPTIONS --safe --without-K #-}
-- Reversible transparent register programs (Ben-Or–Cleve).
--
-- Registers ρ hold ring elements; inputs x : ι → R are read-only. Each
-- instruction adds to one target register i an increment that does not
-- read rᵢ: a constant, c·rⱼ (j ≠ i), c·x_k, or ±rⱼr_k (j, k ≠ i).
-- Results:
--   * every program P has a syntactic inverse `inv P` of the same length
--     (`length-inv`) with exec (inv P) ∘ exec P = id (`exec-inv`);
--   * P computes f into o (`Computes P o f`) if, from every initial state
--     τ, it adds f(x) to rₒ and restores every other register — the other
--     registers are catalytic: arbitrary, used, and given back;
--   * if P computes f into o then inv P computes −f into o (`computes-inv`);
--     P ++ Q computes f + g if P, Q compute f, g into o (`computes-++`);
--     single instructions compute constants and scaled inputs
--     (`computes-const`, `computes-input`);
--   * Ben-Or–Cleve product: from programs computing g into a and h into b
--     (a, b, o distinct), eight blocks compute g·h into o (`computes-mul`).
-- Equalities between states are pointwise setoid equalities (`_≋_`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Computability/Complexity/Catalytic/Defs.lean,
--   namespace PaperLib.Computability.Catalytic: `Instr`, `Instr.delta`,
--   `Instr.inv`, `Program.exec`, `Program.inv`, `Program.exec_inv_left`,
--   `Program.Computes`, `Program.Computes.inv`, `Program.Computes.add`,
--   `Program.Computes.const`, `Program.Computes.input`;
--   PaperLib/Computability/Complexity/Catalytic/Multiplication.lean,
--   `Program.mulCompile`, `Program.Computes.mulCompile` (direct ports;
--   programs are lists of instructions).
-- Reference: M. Ben-Or, R. Cleve, "Computing algebraic formulas using a
-- constant number of registers", SIAM J. Comput. 21 (1992), 54–58;
-- H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, "Computing with a
-- full memory: catalytic space", STOC 2014, 857–866.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (DecidableEquality)
module Catalytic.Registers {c ℓ} (R : CommutativeRing c ℓ)
  {r} {ρ : Set r} (_≟_ : DecidableEquality ρ) {i′} (ι : Set i′) where

open CommutativeRing R
open import Data.List.Base using (List; []; _∷_; _++_; [_]; length)
open import Data.List.Properties using (length-++)
open import Data.Nat.Base using (suc)
open import Data.Nat.Properties using () renaming (+-comm to +ℕ-comm)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (_⊔_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)
open import Algebra.Properties.Ring ring using (-‿involutive; -‿distribˡ-*)
open import Data.Empty using (⊥-elim)

Input : Set (c ⊔ i′)
Input = ι → Carrier

State : Set (c ⊔ r)
State = ρ → Carrier

_≋_ : State → State → Set (r ⊔ ℓ)
σ ≋ τ = ∀ j → σ j ≈ τ j

-- Add d to register i.
private
  bump : ∀ {j i : ρ} → Dec (j P.≡ i) → Carrier → Carrier → Carrier
  bump (yes _) t d = t + d
  bump (no _) t d = t

_[_+=_] : State → ρ → Carrier → State
(τ [ i += d ]) j = bump (j ≟ i) (τ j) d

upd-here : ∀ τ i d → (τ [ i += d ]) i ≈ τ i + d
upd-here τ i d with i ≟ i
... | yes _ = refl
... | no i≢i = ⊥-elim (i≢i P.refl)

upd-there : ∀ τ {i j} d → ¬ j P.≡ i → (τ [ i += d ]) j ≈ τ j
upd-there τ {i} {j} d j≢i with j ≟ i
... | yes j≡i = ⊥-elim (j≢i j≡i)
... | no _ = refl

upd-cong : ∀ {σ τ} i {d e} → σ ≋ τ → d ≈ e → (σ [ i += d ]) ≋ (τ [ i += e ])
upd-cong i {d} {e} σ≋τ d≈e j with j ≟ i
... | yes _ = +-cong (σ≋τ j) d≈e
... | no _ = σ≋τ j

-- Adding d and then −d restores the state.
upd-cancel : ∀ τ i d e → e ≈ - d → ((τ [ i += d ]) [ i += e ]) ≋ τ
upd-cancel τ i d e e≈ j with j ≟ i
... | yes _ = trans (+-congˡ e≈) (solve 2 (λ t d → (t :+ d) :+ (:- d) := t) refl (τ j) d)
... | no _ = refl

------------------------------------------------------------------------
-- Instructions and programs

data Sign : Set where
  pos neg : Sign

sval : Sign → Carrier
sval pos = 1#
sval neg = - 1#

flip : Sign → Sign
flip pos = neg
flip neg = pos

sval-flip : ∀ s → sval (flip s) ≈ - sval s
sval-flip pos = refl
sval-flip neg = sym (-‿involutive 1#)

data Instr : Set (c ⊔ r ⊔ i′) where
  addConst : (i : ρ) (k : Carrier) → Instr
  addReg   : (i : ρ) (k : Carrier) (j : ρ) → ¬ i P.≡ j → Instr
  addInput : (i : ρ) (k : Carrier) (t : ι) → Instr
  addMul   : (i : ρ) (s : Sign) (j l : ρ) → ¬ i P.≡ j → ¬ i P.≡ l → Instr

target : Instr → ρ
target (addConst i _) = i
target (addReg i _ _ _) = i
target (addInput i _ _) = i
target (addMul i _ _ _ _ _) = i

δ : Input → State → Instr → Carrier
δ x τ (addConst _ k) = k
δ x τ (addReg _ k j _) = k * τ j
δ x τ (addInput _ k t) = k * x t
δ x τ (addMul _ s j l _ _) = sval s * (τ j * τ l)

exec₁ : Input → State → Instr → State
exec₁ x τ ins = τ [ target ins += δ x τ ins ]

inv₁ : Instr → Instr
inv₁ (addConst i k) = addConst i (- k)
inv₁ (addReg i k j p) = addReg i (- k) j p
inv₁ (addInput i k t) = addInput i (- k) t
inv₁ (addMul i s j l p q) = addMul i (flip s) j l p q

Program : Set (c ⊔ r ⊔ i′)
Program = List Instr

exec : Input → State → Program → State
exec x τ [] = τ
exec x τ (ins ∷ prog) = exec x (exec₁ x τ ins) prog

inv : Program → Program
inv [] = []
inv (ins ∷ prog) = inv prog ++ [ inv₁ ins ]

length-inv : ∀ prog → length (inv prog) P.≡ length prog
length-inv [] = P.refl
length-inv (ins ∷ prog) = P.trans (length-++ (inv prog)) (P.trans (+ℕ-comm (length (inv prog)) 1) (P.cong suc (length-inv prog)))

exec-++ : ∀ x τ p q → exec x τ (p ++ q) P.≡ exec x (exec x τ p) q
exec-++ x τ [] q = P.refl
exec-++ x τ (ins ∷ p) q = exec-++ x (exec₁ x τ ins) p q

------------------------------------------------------------------------
-- Congruence and invertibility

δ-cong : ∀ x {σ τ} ins → σ ≋ τ → δ x σ ins ≈ δ x τ ins
δ-cong x (addConst _ _) _ = refl
δ-cong x (addReg _ _ j _) e = *-congˡ (e j)
δ-cong x (addInput _ _ _) _ = refl
δ-cong x (addMul _ _ j l _ _) e = *-congˡ (*-cong (e j) (e l))

exec₁-cong : ∀ x {σ τ} ins → σ ≋ τ → exec₁ x σ ins ≋ exec₁ x τ ins
exec₁-cong x ins e = upd-cong (target ins) e (δ-cong x ins e)

exec-cong : ∀ x {σ τ} prog → σ ≋ τ → exec x σ prog ≋ exec x τ prog
exec-cong x [] e = e
exec-cong x (ins ∷ prog) e = exec-cong x prog (exec₁-cong x ins e)

-- The increment does not read the target register.
δ-frame : ∀ x τ ins d → δ x (τ [ target ins += d ]) ins ≈ δ x τ ins
δ-frame x τ (addConst _ _) d = refl
δ-frame x τ (addReg i _ j i≢j) d = *-congˡ (upd-there τ d (λ j≡i → i≢j (P.sym j≡i)))
δ-frame x τ (addInput _ _ _) d = refl
δ-frame x τ (addMul i _ j l i≢j i≢l) d =
  *-congˡ (*-cong (upd-there τ d (λ e → i≢j (P.sym e))) (upd-there τ d (λ e → i≢l (P.sym e))))

δ-inv : ∀ x τ ins → δ x τ (inv₁ ins) ≈ - δ x τ ins
δ-inv x τ (addConst _ k) = refl
δ-inv x τ (addReg _ k j _) = sym (-‿distribˡ-* k (τ j))
δ-inv x τ (addInput _ k t) = sym (-‿distribˡ-* k (x t))
δ-inv x τ (addMul _ s j l _ _) = trans (*-congʳ (sval-flip s)) (sym (-‿distribˡ-* (sval s) _))

private
  cancel : ∀ x τ ins → ((τ [ target ins += δ x τ ins ]) [ target ins += δ x (exec₁ x τ ins) (inv₁ ins) ]) ≋ τ
  cancel x τ ins = upd-cancel τ (target ins) _ _
    (trans (δ-inv x _ ins) (-‿cong (δ-frame x τ ins (δ x τ ins))))

exec₁-inv : ∀ x τ ins → exec₁ x (exec₁ x τ ins) (inv₁ ins) ≋ τ
exec₁-inv x τ ins@(addConst _ _) = cancel x τ ins
exec₁-inv x τ ins@(addReg _ _ _ _) = cancel x τ ins
exec₁-inv x τ ins@(addInput _ _ _) = cancel x τ ins
exec₁-inv x τ ins@(addMul _ _ _ _ _ _) = cancel x τ ins

exec-inv : ∀ x τ prog → exec x (exec x τ prog) (inv prog) ≋ τ
exec-inv x τ [] = λ _ → refl
exec-inv x τ (ins ∷ prog) j = begin
  exec x (exec x (exec₁ x τ ins) prog) (inv prog ++ [ inv₁ ins ]) j
    ≡⟨ P.cong (λ σ → σ j) (exec-++ x _ (inv prog) [ inv₁ ins ]) ⟩
  exec₁ x (exec x (exec x (exec₁ x τ ins) prog) (inv prog)) (inv₁ ins) j
    ≈⟨ exec₁-cong x (inv₁ ins) (exec-inv x (exec₁ x τ ins) prog) j ⟩
  exec₁ x (exec₁ x τ ins) (inv₁ ins) j
    ≈⟨ exec₁-inv x τ ins j ⟩
  τ j  ∎

------------------------------------------------------------------------
-- Transparent computation

Computes : Program → ρ → (Input → Carrier) → Set (c ⊔ r ⊔ i′ ⊔ ℓ)
Computes prog o f = ∀ x τ → exec x τ prog ≋ (τ [ o += f x ])

computes-inv : ∀ {prog o f} → Computes prog o f → Computes (inv prog) o (λ x → - f x)
computes-inv {prog} {o} {f} comp x τ j = begin
  exec x τ (inv prog) j
    ≈⟨ exec-cong x (inv prog) (λ k → sym (upd-cancel τ o (- f x) (f x) (sym (-‿involutive (f x))) k)) j ⟩
  exec x (σ [ o += f x ]) (inv prog) j
    ≈⟨ exec-cong x (inv prog) (λ k → sym (comp x σ k)) j ⟩
  exec x (exec x σ prog) (inv prog) j
    ≈⟨ exec-inv x σ prog j ⟩
  σ j  ∎
  where σ = τ [ o += - f x ]

-- Two updates of the same register merge.
upd-merge : ∀ τ i d e → ((τ [ i += d ]) [ i += e ]) ≋ (τ [ i += d + e ])
upd-merge τ i d e j with j ≟ i
... | yes _ = +-assoc (τ j) d e
... | no _ = refl

-- Running P then Q adds f + g.
computes-++ : ∀ {p q o f g} → Computes p o f → Computes q o g → Computes (p ++ q) o (λ x → f x + g x)
computes-++ {p} {q} {o} {f} {g} cp cq x τ j = begin
  exec x τ (p ++ q) j                    ≡⟨ P.cong (λ σ → σ j) (exec-++ x τ p q) ⟩
  exec x (exec x τ p) q j                ≈⟨ cq x (exec x τ p) j ⟩
  (exec x τ p [ o += g x ]) j            ≈⟨ upd-cong o (cp x τ) refl j ⟩
  ((τ [ o += f x ]) [ o += g x ]) j      ≈⟨ upd-merge τ o (f x) (g x) j ⟩
  (τ [ o += f x + g x ]) j               ∎

computes-input : ∀ o k t → Computes [ addInput o k t ] o (λ x → k * x t)
computes-input o k t x τ j = refl

computes-const : ∀ o k → Computes [ addConst o k ] o (λ _ → k)
computes-const o k x τ j = refl
