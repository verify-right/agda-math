{-# OPTIONS --safe --without-K #-}
-- The even-weight code of length 3 is MDS: d = 2 and M = 4 = 2^(3 − 2 + 1).
module Codes.SingletonExample where

open import Data.List.Base using (length)
open import Data.Nat.Base using (_≤_; _^_)
open import Codes.PlotkinExample using (even; far)
open import Codes.Singleton

bound : length even ≤ 2 ^ 2
bound = singleton 2 far
