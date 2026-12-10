{-# OPTIONS --safe --without-K #-}
-- The Lee ball of radius 2 in ℤ³ has V 3 2 = 25 points
-- (= 1 + 2·3·2 + 4·3·1 = Σⱼ 2ʲ C(3, j) C(2, j)), as does radius 3 in ℤ².
module Lee.BallVolumeExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lee.BallVolume

v32 : V 3 2 ≡ 25
v32 = refl

v23 : V 2 3 ≡ 25
v23 = refl
