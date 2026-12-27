# Scala examples

Property tests of mathematics formalized in this library, written with [ZIO Test](https://zio.dev/reference/test/).
They check identities on random inputs and finite statements on all cases. They are not proofs; the proofs are in `src/`
and in `agda-polynomial-algebra`.

```
cd examples/scala
sbt test
```

| File | Mathematics |
|---|---|
| `Golden.scala` | The ring ℤ[φ], φ² = φ + 1, with conjugation and norm |
| `FermatFive.scala` | The identities used in the descent for x⁵ + y⁵ = z⁵, and fifth powers modulo 25 |
| `Folds.scala` | Maximum, ∃, ∀ and the image of a map as folds (`Algebra.FinMax`, `Algebra.FinQuantifier`) |

Fifth powers of units modulo 25 are 1, 7, 18 and 24, and no two of them sum to a third. So x⁵ + y⁵ = z⁵ has no solution with
5 ∤ xyz. One test shows that the condition is needed: 0 + 1 ≡ 1.
