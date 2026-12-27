package fermat

/** A commutative monoid, given by its operation. */
final case class Fold[A](empty: A, combine: (A, A) => A):
  def apply(xs: Seq[A]): A = xs.foldRight(empty)(combine)

  /** (push f w)(j) = the fold of w(i) over the i with f(i) = j; f maps indices of w to 0 until m. */
  def push(f: Seq[Int], m: Int)(w: Seq[A]): Seq[A] =
    (0 until m).map(j => apply(f.zip(w).collect { case (`j`, a) => a }))

object Fold:
  val max: Fold[Int]     = Fold(0, _ max _)
  val any: Fold[Boolean] = Fold(false, _ || _)
  val all: Fold[Boolean] = Fold(true, _ && _)

  /** Characteristic function of the image of f. */
  def image(f: Seq[Int], m: Int): Seq[Boolean] = (0 until m).map(f.contains)
