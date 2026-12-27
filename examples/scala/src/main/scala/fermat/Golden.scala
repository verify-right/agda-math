package fermat

/** The element a + bφ of ℤ[φ], where φ² = φ + 1. */
final case class Golden(a: BigInt, b: BigInt):
  def +(y: Golden): Golden = Golden(a + y.a, b + y.b)
  def unary_- : Golden     = Golden(-a, -b)
  def -(y: Golden): Golden = this + -y
  def *(y: Golden): Golden = Golden(a * y.a + b * y.b, a * y.b + b * y.a + b * y.b)

  def pow(n: Int): Golden = List.fill(n)(this).foldLeft(Golden.one)(_ * _)

  /** The nontrivial automorphism, φ ↦ 1 − φ. */
  def conjugate: Golden = Golden(a + b, -b)

  /** N(a + bφ) = a² + ab − b², the product with the conjugate. */
  def norm: BigInt = a * a + a * b - b * b

object Golden:
  val zero: Golden = Golden(0, 0)
  val one: Golden  = Golden(1, 0)
  val phi: Golden  = Golden(0, 1)

  def fromInt(n: BigInt): Golden = Golden(n, 0)
