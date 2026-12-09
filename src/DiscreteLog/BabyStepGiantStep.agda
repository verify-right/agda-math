{-# OPTIONS --safe --without-K #-}
-- Discrete logarithms by exhaustive search and by baby-step giant-step.
--
-- In an abelian group G (written additively) with decidable equality,
-- given P, Q ∈ G:
--   * `linear P Q n` tests k = 0, 1, …, n − 1 for k·P = Q. Any returned k
--     satisfies k·P = Q and k < n (`linear-sound`); if Q = k·P for some
--     k < n, a value is returned (`linear-complete`).
--   * `bsgs P Q N` tests pairs (j, i) with i, j < N for
--     Q − (jN)·P = i·P, and returns k = jN + i. Any returned k satisfies
--     k·P = Q and k < N² (`bsgs-sound`); if Q = k·P for some k < N², a value
--     is returned (`bsgs-complete`), because k = (k div N)·N + k mod N.
-- With a lookup table of the N baby steps i·P, the search makes N giant
-- steps instead of N² tests; this module proves correctness, not cost.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Computability/Complexity/AlgorithmicNumberTheory/DiscreteLog.lean,
--   `PaperLib.Computability.seqAddDiscreteLog_eq_some_iff`,
--   `seqAddDiscreteLog_nsmul`, `bsgsAddSearch_spec`,
--   `bsgsAddSearch_eq_some_of_ceil_sqrt_le`. Constructive counterpart: the
--   order of P is not used. The Lean search uses i ∈ [1, N] and recovers k
--   in [1, ord P]; here i ∈ [0, N) and the result is some logarithm below N².
-- Reference: D. Shanks, "Class number, a theory of factorization, and
-- genera", Proc. Symp. Pure Math. 20 (1971), 415–440.
open import Algebra.Bundles using (AbelianGroup)
open import Relation.Binary.Definitions using (Decidable)
module DiscreteLog.BabyStepGiantStep {c ℓ} (G : AbelianGroup c ℓ)
  (_≟_ : Decidable (AbelianGroup._≈_ G)) where

open AbelianGroup G renaming (_∙_ to _+_; ε to 0#; _⁻¹ to -_)
open import Algebra.Properties.Monoid.Mult monoid using (_×_; ×-homo-+; ×-congˡ)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; upTo; cartesianProduct)
open import Data.List.Membership.Propositional.Properties
  using (∈-upTo⁺; ∈-upTo⁻; ∈-cartesianProduct⁺; ∈-cartesianProduct⁻)
open import Data.Maybe.Base as Maybe using (Maybe; just)
open import Data.Nat.Base as ℕ using (ℕ; _<_; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n; m<n*o⇒m/o<n)
open import Data.Product.Base using (_,_; ∃-syntax) renaming (_×_ to _∧_)
open import Relation.Nullary.Decidable using (does; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Search.First

private
  test-true : ∀ {x y} → x ≈ y → does (x ≟ y) P.≡ Bool.true
  test-true {x} {y} e with x ≟ y
  ... | yes _ = P.refl
  ... | no ne = Data.Empty.⊥-elim (ne e)
    where import Data.Empty
  test-sound : ∀ {x y} → does (x ≟ y) P.≡ Bool.true → x ≈ y
  test-sound {x} {y} e with x ≟ y
  test-sound e | yes p = p
  test-sound () | no _

------------------------------------------------------------------------
-- Exhaustive search

linear : Carrier → Carrier → ℕ → Maybe ℕ
linear P Q n = first (λ k → does ((k × P) ≟ Q)) (upTo n)

linear-sound : ∀ P Q n {k} → linear P Q n P.≡ just k → (k × P ≈ Q) ∧ k < n
linear-sound P Q n e with first-sound _ (upTo n) e
... | t , m = test-sound t , ∈-upTo⁻ m

linear-complete : ∀ P Q n k → k × P ≈ Q → k < n → ∃[ k′ ] linear P Q n P.≡ just k′
linear-complete P Q n k e k<n = first-complete _ (upTo n) (∈-upTo⁺ k<n) (test-true e)

------------------------------------------------------------------------
-- Baby-step giant-step

giant : Carrier → Carrier → ℕ → ℕ → Carrier
giant P Q N j = Q - ((j ℕ.* N) × P)

collide : Carrier → Carrier → ℕ → ℕ ∧ ℕ → Bool
collide P Q N (j , i) = does (giant P Q N j ≟ (i × P))

bsgs : Carrier → Carrier → ℕ → Maybe ℕ
bsgs P Q N = Maybe.map (λ (j , i) → j ℕ.* N ℕ.+ i) (first (collide P Q N) (cartesianProduct (upTo N) (upTo N)))

-- Q − b = c implies Q = b + c.
private
  solve-sub : ∀ {q b c} → q - b ≈ c → q ≈ b + c
  solve-sub {q} {b} {c} e = begin
    q                  ≈⟨ identityʳ q ⟨
    q + 0#             ≈⟨ ∙-congˡ (inverseˡ b) ⟨
    q + (- b + b)      ≈⟨ assoc q (- b) b ⟨
    (q - b) + b        ≈⟨ ∙-congʳ e ⟩
    c + b              ≈⟨ comm c b ⟩
    b + c              ∎

  sub-solve : ∀ {q b c} → q ≈ b + c → q - b ≈ c
  sub-solve {q} {b} {c} e = begin
    q - b              ≈⟨ ∙-congʳ e ⟩
    (b + c) + - b      ≈⟨ ∙-congʳ (comm b c) ⟩
    (c + b) + - b      ≈⟨ assoc c b (- b) ⟩
    c + (b + - b)      ≈⟨ ∙-congˡ (inverseʳ b) ⟩
    c + 0#             ≈⟨ identityʳ c ⟩
    c                  ∎

  bound : ∀ {N j i} → j < N → i < N → j ℕ.* N ℕ.+ i < N ℕ.* N
  bound {N} {j} {i} j<N i<N = ℕP.≤-trans (ℕP.+-monoʳ-< (j ℕ.* N) i<N)
    (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm (j ℕ.* N) N)) (ℕP.*-monoˡ-≤ N j<N))

bsgs-sound : ∀ P Q N {k} → bsgs P Q N P.≡ just k → (k × P ≈ Q) ∧ k < N ℕ.* N
bsgs-sound P Q N e with first (collide P Q N) (cartesianProduct (upTo N) (upTo N)) in found
bsgs-sound P Q N P.refl | just (j , i) with first-sound _ (cartesianProduct (upTo N) (upTo N)) found
... | t , m with ∈-cartesianProduct⁻ (upTo N) (upTo N) m
... | jm , im = (begin
    (j ℕ.* N ℕ.+ i) × P          ≈⟨ ×-homo-+ P (j ℕ.* N) i ⟩
    (j ℕ.* N) × P + i × P        ≈⟨ solve-sub (test-sound t) ⟨
    Q                            ∎) , bound (∈-upTo⁻ jm) (∈-upTo⁻ im)

bsgs-complete : ∀ P Q N k → k × P ≈ Q → k < N ℕ.* N → ∃[ k′ ] bsgs P Q N P.≡ just k′
bsgs-complete P Q ℕ.zero k e ()
bsgs-complete P Q N@(ℕ.suc _) k e k< with
  first-complete (collide P Q N) (cartesianProduct (upTo N) (upTo N))
    (∈-cartesianProduct⁺ (∈-upTo⁺ (m<n*o⇒m/o<n {k} {N} {N} k<)) (∈-upTo⁺ (m%n<n k N)))
    (test-true (sub-solve (begin
      Q                                ≈⟨ e ⟨
      k × P                            ≈⟨ ×-congˡ (P.trans (m≡m%n+[m/n]*n k N) (ℕP.+-comm (k % N) _)) ⟩
      ((k / N) ℕ.* N ℕ.+ k % N) × P    ≈⟨ ×-homo-+ P ((k / N) ℕ.* N) (k % N) ⟩
      ((k / N) ℕ.* N) × P + (k % N) × P ∎)))
... | (j , i) , found = j ℕ.* N ℕ.+ i , P.cong (Maybe.map _) found
