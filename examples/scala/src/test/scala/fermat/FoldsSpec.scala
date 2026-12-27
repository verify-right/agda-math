package fermat

import zio.test.*

object FoldsSpec extends ZIOSpecDefault:
  private val size = 5

  private def map(from: Int, to: Int) = Gen.listOfN(from)(Gen.int(0, to - 1))
  private val naturals = Gen.listOfBounded(0, 8)(Gen.int(0, 100))
  private val booleans = Gen.listOfBounded(0, 8)(Gen.boolean)

  def spec = suite("Maximum, quantifiers and images as folds")(
    test("max f ≤ k exactly when every f(i) ≤ k")(
      check(naturals, Gen.int(0, 100))((f, k) => assertTrue((Fold.max(f) <= k) == f.forall(_ <= k)))
    ),
    test("any and all are the two quantifiers")(
      check(booleans)(p => assertTrue(Fold.any(p) == p.exists(identity), Fold.all(p) == p.forall(identity)))
    ),
    test("the image of f is ∃ along f of the full set")(
      check(map(6, size))(f => assertTrue(Fold.image(f, size) == Fold.any.push(f, size)(f.map(_ => true))))
    ),
    test("the image of f lies in S exactly when every f(x) does")(
      check(map(6, size), Gen.listOfN(size)(Gen.boolean))((f, s) =>
        assertTrue(Fold.image(f, size).zip(s).forall((i, b) => !i || b) == f.forall(s))
      )
    ),
    test("the image of g ∘ f is ∃ along g of the image of f")(
      check(map(6, size), map(size, 4))((f, g) =>
        assertTrue(Fold.image(f.map(g), 4) == Fold.any.push(g, 4)(Fold.image(f, size)))
      )
    )
  )
