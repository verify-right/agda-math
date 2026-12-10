{-# OPTIONS --safe --without-K #-}
-- The rooted cluster inequality for hypergraph edge counts.
--
-- Edges e < m have vertex sets V e ⊆ Fin n. For an edge set F, |F| is its
-- number of edges and wt F an additive weight that splits over a
-- component and the rest (`wt-split`): |⋃F|, or the vector of covered
-- vertices per colour. Let q be nonnegative and submultiplicative,
-- q(a ⊕ b) ≤ q(a)·q(b) (fixed weight: `Rational.SliceWeight`; independent
-- colour classes: products, `Combinatorics.ColouredUnion`), and put
--   S_k = Σ_{|F| = k} q(wt F)                (binomial moments E[C(X, k)]),
--   D_s = Σ_{C connected, |C| = s} q(wt C)   (connected-cluster weights).
-- Then for every j ≥ 1 (`rooted`)
--   j·S_j ≤ Σ_{s=1}^{j} s·D_s·S_{j−s},
-- which is the hypothesis `Rooted` of `Algebra.ClusterRecurrence`, so
-- S_j ≤ [zʲ] exp(Σ_s D_s zˢ).
-- Proof: j·S_j = Σ_F Σ_{e ∈ F} q(|⋃F|). Send (F, e) to (C, e, F′) with C
-- the component of e and F′ = F ∖ C (`Combinatorics.Components`): C is
-- connected and contains e, |F| = |C| + |F′|, and |⋃F| = |⋃C| + |⋃F′|
-- because no edge of C meets an edge of F′ (`wt-split`), so
-- q(wt F) ≤ q(wt C)·q(wt F′). F = C ∪ F′ is recovered, so
-- `Combinatorics.SubsetSums.decompose` applies; summing the marked edge
-- gives the factor s = |C|.
-- Source: Harel, Mousset, Samotij, arXiv:1904.08212v2, Lemma 8.5 (finite
--   fixed-weight version, HQC seed-free report §4).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Combinatorics.Components
module Combinatorics.ClusterRooted {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  {n m : ℕ} (V : Fin m → Fin n → Bool)
  -- An additive weight of edge sets: |⋃F|, or the vector of covered
  -- vertices per colour (`Combinatorics.ColouredUnion`).
  {Wt : Set} (_⊕_ : Wt → Wt → Wt) (wt : Vec Bool m → Wt)
  (wt-split : ∀ F e → wt F ≡ wt (Combinatorics.Components.comp V F e) ⊕ wt (Combinatorics.Components.rest V F e))
  (q : Wt → CommutativeRing.Carrier R)
  (q-nonneg : ∀ k → Ordered._≤_ O (CommutativeRing.0# R) (q k))
  (q-sub : ∀ a b → Ordered._≤_ O (q (a ⊕ b)) (CommutativeRing._*_ R (q a) (q b))) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using ()
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl)
open import Data.Nat.Base as ℕ using (zero; suc; _∸_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_)
import Data.Nat.Properties as NP
import Data.Fin.Base as F
open import Data.Bool.Base using (true; false; _∧_)
open import Data.Vec.Base using (Vec; lookup)
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Monoid.Mult +-monoid using (×-homo-+)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Combinatorics.SubsetSums (CommutativeRing.commutativeSemiring R) O
open import Combinatorics.Components V
open import Algebra.ClusterRecurrence R O using (ι; cluster)
import Algebra.RangeSum
open Algebra.RangeSum semiring using () renaming (sum to rsum; sum-cong to rsum-cong; sum-+ to rsum-+)

S : ℕ → Carrier
S k = ΣV (λ F → [ size F ≡ᵇ k ] * q (wt F))

Dc : ℕ → Carrier
Dc s = ΣV (λ C → [ conn C ] * ([ size C ≡ᵇ s ] * q (wt C)))

private
  ind-nonneg : ∀ b → 0# ≤ [ b ]
  ind-nonneg true = 0≤1
  ind-nonneg false = ≤-refl

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  one : ∀ {b} → b PE.≡ true → [ b ] ≈ 1#
  one PE.refl = refl

  ind-∧ : ∀ x y → [ x ∧ y ] ≈ [ x ] * [ y ]
  ind-∧ true y = sym (*-identityˡ _)
  ind-∧ false y = sym (zeroˡ _)

  ≡ᵇ-sound : ∀ a b → (a ≡ᵇ b) PE.≡ true → a PE.≡ b
  ≡ᵇ-sound a b e = NP.≡ᵇ⇒≡ a b (PE.subst Data.Bool.Base.T (PE.sym e) _)
    where import Data.Bool.Base

  ≤ᵇ-true : ∀ a b → a ℕ.≤ b → (a ≤ᵇ b) PE.≡ true
  ≤ᵇ-true a b le = T-to (NP.≤⇒≤ᵇ le)
    where
    T-to : ∀ {x} → Data.Bool.Base.T x → x PE.≡ true
    T-to {true} _ = PE.refl
    import Data.Bool.Base

  -- Σ_e [b e] = ι (number of true entries).
  count-ι : ∀ {k} (b : Fin k → Bool) → sum {k} (λ e → [ b e ]) ≈ ι (Σℕ {k} (λ e → ιℕ (b e)))
  count-ι {zero} b = refl
  count-ι {suc k} b = trans (+-cong (head (b F.zero)) (count-ι (λ e → b (F.suc e)))) (sym (×-homo-+ 1# (ιℕ (b F.zero)) _))
    where
    head : ∀ x → [ x ] ≈ ι (ιℕ x)
    head true = sym (+-identityʳ 1#)
    head false = refl

------------------------------------------------------------------------
-- The pointwise bound and the decomposition.

module Rooted (J : ℕ) where
  L : Vec Bool m → Fin m → Carrier
  L G e = [ lookup G e ] * ([ size G ≡ᵇ J ] * q (wt G))

  Rt : Vec Bool m → Fin m → Vec Bool m → Carrier
  Rt C e D = [ lookup C e ] * ([ conn C ] * ([ 1 ≤ᵇ size C ] * ([ size C ℕ.+ size D ≡ᵇ J ] * (q (wt C) * q (wt D)))))

  Rt-nonneg : ∀ C e D → 0# ≤ Rt C e D
  Rt-nonneg C e D = mul-nonneg (ind-nonneg _) (mul-nonneg (ind-nonneg _) (mul-nonneg (ind-nonneg _)
    (mul-nonneg (ind-nonneg _) (mul-nonneg (q-nonneg _) (q-nonneg _)))))

  bound : ∀ G e → L G e ≤ Rt (comp G e) e (rest G e)
  bound G e with lookup G e in inG
  ... | false = ≤-trans (≤-reflexive (zeroˡ _)) (Rt-nonneg (comp G e) e (rest G e))
  ... | true with size G ≡ᵇ J in hs
  ...   | false = ≤-trans (≤-reflexive (trans (*-identityˡ _) (zeroˡ _))) (Rt-nonneg (comp G e) e (rest G e))
  ...   | true = ≤-trans (≤-reflexive (trans (*-identityˡ _) (*-identityˡ _)))
            (≤-trans (≤-reflexive (reflexive (PE.cong q (wt-split G e))))
              (≤-trans (q-sub (wt C) (wt D)) (≤-reflexive (sym value))))
    where
    C = comp G e
    D = rest G e
    sizes : (size C ℕ.+ size D ≡ᵇ J) PE.≡ true
    sizes = PE.trans (PE.cong (_≡ᵇ J) (PE.sym (size-split G e))) hs
    value : Rt C e D ≈ q (wt C) * q (wt D)
    value = trans (*-cong (one (root G e inG)) (*-cong (one (connected G e))
        (*-cong (one (≤ᵇ-true 1 (size C) (size-root G e inG))) (*-congʳ (one sizes)))))
      (trans (*-identityˡ _) (trans (*-identityˡ _) (trans (*-identityˡ _) (*-identityˡ _))))

  raw : ΣV (λ G → sum {m} (λ e → L G e)) ≤ sum {m} (λ e → ΣV (λ C → ΣV (λ D → Rt C e D)))
  raw = decompose L Rt comp rest join rebuild bound Rt-nonneg

------------------------------------------------------------------------
-- Rewriting both sides.

private
  rsum-zero : ∀ J (f : ℕ → Carrier) → (∀ i → f i ≈ 0#) → rsum J f ≈ 0#
  rsum-zero zero f h = refl
  rsum-zero (suc J) f h = trans (+-cong (h 0) (rsum-zero J _ (λ i → h (suc i)))) (+-identityˡ 0#)

  -- (1 + a + b = J) iff a < J and b = J − (a + 1).
  test : ∀ a b J → (suc a ℕ.+ b ≡ᵇ J) PE.≡ ((a <ᵇ J) ∧ (b ≡ᵇ J ∸ suc a))
  test a b zero = PE.refl
  test zero b (suc J) = PE.refl
  test (suc a) b (suc J) = test a b J

  -- Σ_{i<J} [a = i]·h(i) = [a < J]·h(a).
  rpoint : ∀ J a (h : ℕ → Carrier) → rsum J (λ i → [ a ≡ᵇ i ] * h i) ≈ [ a <ᵇ J ] * h a
  rpoint zero a h = sym (zeroˡ (h a))
  rpoint (suc J) zero h = trans (+-cong refl (rsum-zero J _ (λ i → zeroˡ _))) (+-identityʳ _)
  rpoint (suc J) (suc a) h = trans (+-cong (zeroˡ _) (rpoint J a (λ i → h (suc i)))) (+-identityˡ _)

  num : ∀ J a b → [ 1 ≤ᵇ a ] * ([ a ℕ.+ b ≡ᵇ J ] * ι a) ≈ rsum J (λ i → ι (suc i) * ([ a ≡ᵇ suc i ] * [ b ≡ᵇ J ∸ suc i ]))
  num J zero b = trans (zeroˡ _) (sym (rsum-zero J _ (λ i → trans (*-congˡ (zeroˡ _)) (zeroʳ _))))
  num J (suc a) b = begin
    [ true ] * ([ suc a ℕ.+ b ≡ᵇ J ] * ι (suc a))
      ≈⟨ trans (*-identityˡ _) (*-congʳ (trans (reflexive (PE.cong [_] (test a b J))) (ind-∧ (a <ᵇ J) _))) ⟩
    ([ a <ᵇ J ] * [ b ≡ᵇ J ∸ suc a ]) * ι (suc a)
      ≈⟨ trans (*-assoc _ _ _) (*-congˡ (*-comm _ _)) ⟩
    [ a <ᵇ J ] * (ι (suc a) * [ b ≡ᵇ J ∸ suc a ])
      ≈⟨ sym (rpoint J a (λ i → ι (suc i) * [ b ≡ᵇ J ∸ suc i ])) ⟩
    rsum J (λ i → [ a ≡ᵇ i ] * (ι (suc i) * [ b ≡ᵇ J ∸ suc i ]))
      ≈⟨ rsum-cong J (λ i → trans (sym (*-assoc _ _ _)) (trans (*-congʳ (*-comm _ _)) (*-assoc _ _ _))) ⟩
    rsum J (λ i → ι (suc i) * ([ a ≡ᵇ i ] * [ b ≡ᵇ J ∸ suc i ])) ∎
    where open import Relation.Binary.Reasoning.Setoid setoid

  rsum-scale : ∀ J a (f : ℕ → Carrier) → rsum J (λ i → f i * a) ≈ rsum J f * a
  rsum-scale zero a f = sym (zeroˡ a)
  rsum-scale (suc J) a f = trans (+-congˡ (rsum-scale J a _)) (sym (distribʳ a _ _))

  ΣV-rsum : ∀ {k} J (f : Vec Bool k → ℕ → Carrier) → ΣV (λ u → rsum J (f u)) ≈ rsum J (λ i → ΣV (λ u → f u i))
  ΣV-rsum {k} zero f = zero-ΣV {k}
    where
    zero-ΣV : ∀ {k} → ΣV {k} (λ _ → 0#) ≈ 0#
    zero-ΣV {zero} = refl
    zero-ΣV {suc k} = trans (+-cong (zero-ΣV {k}) (zero-ΣV {k})) (+-identityˡ 0#)
  ΣV-rsum {k} (suc J) f = trans (ΣV-+ {k} (λ u → f u 0) (λ u → rsum J (λ i → f u (suc i)))) (+-congˡ (ΣV-rsum J (λ u i → f u (suc i))))

  Σ-scaleʳ : ∀ {k} (a : Fin k → Carrier) x → sum {k} (λ e → a e * x) ≈ sum {k} a * x
  Σ-scaleʳ {k} a x = trans (sum-cong-≋ {k} (λ e → *-comm (a e) x)) (trans (sym (*-distribˡ-sum {k} x a)) (*-comm x _))
    where open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)

module Sides (J : ℕ) where
  open Rooted J

  lhs : ΣV (λ G → sum {m} (λ e → L G e)) ≈ ι J * S J
  lhs = trans (ΣV-cong {m} λ G → trans (Σ-scaleʳ (λ e → [ lookup G e ]) ([ size G ≡ᵇ J ] * q (wt G))) (trans (*-congʳ (count-ι (lookup G))) (fix G)))
    (ΣV-scale (ι J) (λ G → [ size G ≡ᵇ J ] * q (wt G)))
    where
    fix : ∀ G → ι (size G) * ([ size G ≡ᵇ J ] * q (wt G)) ≈ ι J * ([ size G ≡ᵇ J ] * q (wt G))
    fix G with size G ≡ᵇ J in hs
    ... | true = reflexive (PE.cong (λ k → ι k * (1# * q (wt G))) (≡ᵇ-sound (size G) J hs))
    ... | false = trans (*-congˡ (zeroˡ _)) (trans (zeroʳ _) (sym (trans (*-congˡ (zeroˡ _)) (zeroʳ _))))

  rhs : sum {m} (λ e → ΣV (λ C → ΣV (λ D → Rt C e D))) ≈ cluster Dc S J
  rhs = begin
    sum {m} (λ e → ΣV (λ C → ΣV (λ D → Rt C e D)))
      ≈⟨ sym (trans (ΣV-cong λ C → ΣV-Σ (λ D e → Rt C e D)) (ΣV-Σ (λ C e → ΣV (λ D → Rt C e D)))) ⟩
    ΣV (λ C → ΣV (λ D → sum {m} (λ e → Rt C e D)))
      ≈⟨ ΣV-cong {m} (λ C → ΣV-cong {m} λ D → trans (Σ-scaleʳ (λ e → [ lookup C e ]) (W C D)) (*-congʳ (count-ι (lookup C)))) ⟩
    ΣV (λ C → ΣV (λ D → ι (size C) * W C D))
      ≈⟨ ΣV-cong (λ C → ΣV-cong λ D → expand C D) ⟩
    ΣV (λ C → ΣV (λ D → rsum J (λ i → A i C * B i D)))
      ≈⟨ ΣV-cong (λ C → ΣV-rsum J (λ D i → A i C * B i D)) ⟩
    ΣV (λ C → rsum J (λ i → ΣV (λ D → A i C * B i D)))
      ≈⟨ ΣV-rsum J (λ C i → ΣV (λ D → A i C * B i D)) ⟩
    rsum J (λ i → ΣV (λ C → ΣV (λ D → A i C * B i D)))
      ≈⟨ rsum-cong J (λ i → trans (ΣV-cong λ C → ΣV-scale (A i C) (B i)) (trans (Σ-scaleV (λ C → A i C) (ΣV (B i))) (*-congʳ (ΣV-scale {m} (ι (suc i)) (λ C → [ conn C ] * ([ size C ≡ᵇ suc i ] * q (wt C))))))) ⟩
    rsum J (λ i → ι (suc i) * Dc (suc i) * S (J ∸ suc i)) ∎
    where
    open import Relation.Binary.Reasoning.Setoid setoid
    W : Vec Bool m → Vec Bool m → Carrier
    W C D = [ conn C ] * ([ 1 ≤ᵇ size C ] * ([ size C ℕ.+ size D ≡ᵇ J ] * (q (wt C) * q (wt D))))
    A : ℕ → Vec Bool m → Carrier
    A i C = ι (suc i) * ([ conn C ] * ([ size C ≡ᵇ suc i ] * q (wt C)))
    B : ℕ → Vec Bool m → Carrier
    B i D = [ size D ≡ᵇ J ∸ suc i ] * q (wt D)
    Σ-scaleV : (a : Vec Bool m → Carrier) (x : Carrier) → ΣV (λ C → a C * x) ≈ ΣV a * x
    Σ-scaleV a x = trans (ΣV-cong λ C → *-comm (a C) x) (trans (ΣV-scale x a) (*-comm x _))
    expand : ∀ C D → ι (size C) * W C D ≈ rsum J (λ i → A i C * B i D)
    expand C D = begin
      ι (size C) * W C D
        ≈⟨ arrange (ι (size C)) [ conn C ] [ 1 ≤ᵇ size C ] [ size C ℕ.+ size D ≡ᵇ J ] (q (wt C)) (q (wt D)) ⟩
      ([ 1 ≤ᵇ size C ] * ([ size C ℕ.+ size D ≡ᵇ J ] * ι (size C))) * ([ conn C ] * (q (wt C) * q (wt D)))
        ≈⟨ *-congʳ (num J (size C) (size D)) ⟩
      rsum J (λ i → ι (suc i) * ([ size C ≡ᵇ suc i ] * [ size D ≡ᵇ J ∸ suc i ])) * ([ conn C ] * (q (wt C) * q (wt D)))
        ≈⟨ sym (rsum-scale J _ _) ⟩
      rsum J (λ i → ι (suc i) * ([ size C ≡ᵇ suc i ] * [ size D ≡ᵇ J ∸ suc i ]) * ([ conn C ] * (q (wt C) * q (wt D))))
        ≈⟨ rsum-cong J (λ i → arrange′ (ι (suc i)) [ size C ≡ᵇ suc i ] [ size D ≡ᵇ J ∸ suc i ] [ conn C ] (q (wt C)) (q (wt D))) ⟩
      rsum J (λ i → A i C * B i D) ∎
      where
      open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
      arrange : ∀ s c o e x y → s * (c * (o * (e * (x * y)))) ≈ (o * (e * s)) * (c * (x * y))
      arrange s c o e x y = solve 6 (λ s c o e x y → s :* (c :* (o :* (e :* (x :* y)))) := (o :* (e :* s)) :* (c :* (x :* y))) refl s c o e x y
      arrange′ : ∀ t a b c x y → t * (a * b) * (c * (x * y)) ≈ t * (c * (a * x)) * (b * y)
      arrange′ t a b c x y = solve 6 (λ t a b c x y → t :* (a :* b) :* (c :* (x :* y)) := t :* (c :* (a :* x)) :* (b :* y)) refl t a b c x y

-- j·S_j ≤ Σ_{s=1}^{j} s·D_s·S_{j−s}.
rooted : ∀ J → ι J * S J ≤ cluster Dc S J
rooted J = ≤-trans (≤-reflexive (sym (Sides.lhs J))) (≤-trans (Rooted.raw J) (≤-reflexive (Sides.rhs J)))

-- With `Algebra.ClusterRecurrence`: S_j ≤ c_j for every supersolution c,
-- e.g. c_j = [zʲ] exp(Σ_s D_s zˢ).
module Bound (cancel : ∀ j {x y} → ι (suc j) * x ≤ ι (suc j) * y → x ≤ y) (ι-nonneg : ∀ k → 0# ≤ ι k) where
  open import Algebra.ClusterRecurrence R O using (comparison)

  Dc-nonneg : ∀ s → 0# ≤ Dc s
  Dc-nonneg s = ΣV-nonneg {m} (λ C → mul-nonneg (ind-nonneg (conn C)) (mul-nonneg (ind-nonneg (size C ≡ᵇ s)) (q-nonneg (wt C))))

  moments : (cc : ℕ → Carrier) → S 0 ≤ cc 0 →
    (∀ j → cluster Dc cc (suc j) ≤ ι (suc j) * cc (suc j)) → ∀ j → S j ≤ cc j
  moments cc base super = comparison Dc S cc Dc-nonneg cancel ι-nonneg base (λ j → rooted (suc j)) super
