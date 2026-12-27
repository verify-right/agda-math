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
| `Folds.scala` | Maximum, ∃, ∀ and the image of a map as folds (`Algebra.FinMax`, `Algebra.FinQuantifier`) |
