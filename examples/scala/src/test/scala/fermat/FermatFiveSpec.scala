package fermat

import zio.test.*

object FermatFiveSpec extends ZIOSpecDefault:
  private val bound = BigInt(1000000)
  private val int    = Gen.bigInt(-bound, bound)
  private val golden = int.zip(int).map((a, b) => Golden(a, b))

  def spec = suite("Fermat's equation for exponent five")(
    suite("the ring ℤ[φ]")(
      test("φ² = φ + 1")(assertTrue(Golden.phi * Golden.phi == Golden.phi + Golden.one)),
      test("multiplication is associative, commutative and distributive")(
        check(golden, golden, golden)((x, y, z) =>
          assertTrue((x * y) * z == x * (y * z), x * y == y * x, x * (y + z) == x * y + x * z)
        )
      ),
      test("conjugation is a ring homomorphism")(
        check(golden, golden)((x, y) =>
          assertTrue(
            (x * y).conjugate == x.conjugate * y.conjugate,
            (x + y).conjugate == x.conjugate + y.conjugate
          )
        )
      ),
      test("the norm is multiplicative and is x times its conjugate")(
        check(golden, golden)((x, y) =>
          assertTrue((x * y).norm == x.norm * y.norm, x * x.conjugate == Golden.fromInt(x.norm))
        )
      ),
      test("(y − ȳ)² = 5b² for y = a + bφ")(
        check(golden)(y => assertTrue((y - y.conjugate).pow(2) == Golden.fromInt(5 * y.b * y.b)))
      )
    ),
    suite("the descent")(
      test("the φ-coordinate of (u + vφ)⁵ is 5v·Q(u, v)")(
        check(int, int)((u, v) => assertTrue(Golden(u, v).pow(5).b == 5 * v * FermatFive.quartic(u, v)))
      ),
      test("Q(u, v) is the norm of the next element")(
        check(int, int)((u, v) =>
          assertTrue(FermatFive.quartic(u, v) == FermatFive.next(Golden(u, v)).norm)
        )
      ),
      test("Q(u, v) = N(u + vφ)² + 5uv²(u + v)")(
        check(int, int)((u, v) =>
          assertTrue(FermatFive.quartic(u, v) == Golden(u, v).norm.pow(2) + 5 * u * v * v * (u + v))
        )
      ),
      test("16Q(u, v) = s⁴ + 10s²v² + 5v⁴ with s = 2u + v")(
        check(int, int) { (u, v) =>
          val s = 2 * u + v
          assertTrue(16 * FermatFive.quartic(u, v) == s.pow(4) + 10 * s.pow(2) * v.pow(2) + 5 * v.pow(4))
        }
      ),
      test("if x + z = 5r then x⁵ + z⁵ = 25r·N(a), and N(a) ≡ (xz)² mod 5r")(
        check(int, int) { (x, r) =>
          val z = 5 * r - x
          val n = FermatFive.factor(x, r).norm
          assertTrue(
            x.pow(5) + z.pow(5) == 25 * r * n,
            n == (x * z).pow(2) + (25 * r.pow(3) - 5 * r * x * z) * 5 * r
          )
        }
      )
    ),
    suite("fifth powers modulo 25")(
      test("those of the units are 1, 7, 18, 24")(
        assertTrue(FermatFive.fifthPowers(25)(_ % 5 != 0) == Set(1, 7, 18, 24))
      ),
      test("no sum of two is a third")(
        assertTrue(FermatFive.sums(25)(FermatFive.fifthPowers(25)(_ % 5 != 0)).isEmpty)
      ),
      test("without the condition 5 ∤ xyz there are solutions")(
        assertTrue(FermatFive.sums(25)(FermatFive.fifthPowers(25)(_ => true)).contains((0, 1, 1)))
      )
    )
  )
