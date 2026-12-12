{-# OPTIONS --safe --without-K #-}

-- Process P sends at clock 3; process Q, at clock 1, receives it and
-- moves to max(1, 3) + 1 = 4, after both events.
module Distributed.LamportExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Distributed.Lamport

after-receive : receive 1 3 ≡ 4
after-receive = refl
