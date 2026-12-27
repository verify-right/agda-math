package fermat

/** The computations behind the descent for x⁵ + y⁵ = z⁵. */
object FermatFive:

  /** One descent step: u + vφ ↦ (u² + uv + v²) + v²φ. */
  def next(y: Golden): Golden =
    Golden(y.a * y.a + y.a * y.b + y.b * y.b, y.b * y.b)

  /** Q(u, v) = u⁴ + 2u³v + 4u²v² + 3uv³ + v⁴, the cofactor of 5v in the φ-coordinate of (u + vφ)⁵. */
  def quartic(u: BigInt, v: BigInt): BigInt =
    u.pow(4) + 2 * u.pow(3) * v + 4 * u.pow(2) * v.pow(2) + 3 * u * v.pow(3) + v.pow(4)

  /** For x + z = 5r: the element whose norm N satisfies x⁵ + z⁵ = 25r·N. */
  def factor(x: BigInt, r: BigInt): Golden =
    val z = 5 * r - x
    Golden(10 * r * r - x * z, 5 * r * r)

  /** Fifth powers modulo m of the residues that satisfy `keep`. */
  def fifthPowers(m: Int)(keep: Int => Boolean): Set[Int] =
    (0 until m).filter(keep).map(x => BigInt(x).modPow(5, m).toInt).toSet

  /** Solutions of a + b ≡ c (mod m) with a, b, c in `s`. */
  def sums(m: Int)(s: Set[Int]): Set[(Int, Int, Int)] =
    for a <- s; b <- s; c = (a + b) % m; if s(c) yield (a, b, c)
