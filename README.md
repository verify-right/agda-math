# Negacyclic multiplication matrices

`Negacyclic.Matrix` represents multiplication by a fixed coefficient vector `b` as a matrix. For a commutative ring, vector length `n`, and coefficient normalizer `nf` satisfying `nf x ≈ x`, theorem `correct` states, for every `i : Fin n`,

```
apply (matrix b) a i ≈ lookup (mul a b) i
```

The relation is the ring's equivalence, not necessarily propositional equality. The proof uses the existing convolution sum and negacyclic reduction from `Polynomial.Negacyclic`. `Negacyclic.Examples` evaluates one integer matrix-vector entry. The modules use `--safe --without-K`.

For example, modulo `X⁴ + 1`, multiplication of `1 + X³` by `1 + 2X` has constant coefficient `−1`: the `2X⁴` term contributes `−2` to the constant coefficient. The example computes this entry by reduction.

For the transpose, when `n > 0`, the expected correspondence is `matrix b` transposed equals the multiplication matrix of the vector `(b₀, −bₙ₋₁, …, −b₁)`. This is the involution induced by `X ↦ X⁻¹ = −Xⁿ⁻¹`. It remains to construct the finite-index reversal and prove the correspondence; it is not a theorem of this library yet.

The related ring setting is described in Lyubashevsky, Peikert and Regev, [On Ideal Lattices and Learning with Errors over Rings](https://doi.org/10.1145/2535925), Section 2. This implementation is an independent constructive formulation, not a port of a named theorem from that paper. Matrix agreement is an algebraic correctness result; it is not a cryptographic security proof.

`Negacyclic.Gram.gram` is the matrix of column inner products of `matrix b`. The theorem `gram-symmetric` proves its symmetry over a commutative ring, including rings with a nontrivial equality relation. For `b = 1 + 2X` at length four, `Negacyclic.Examples.gram-example` computes its first diagonal entry as `5`. This is a general Gram symmetry fact, not yet an autocorrelation or trace formula.

`Negacyclic.Faithful.first-column` proves that column zero of the multiplication matrix recovers every coefficient when the length is positive. Consequently, `injective` shows that pointwise equivalent matrices have coefficientwise equivalent vectors, including the empty vector. This is a constructive negacyclic counterpart of Mathlib's [`Matrix.Fin.circulant_injective`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Circulant.html#Matrix.Fin.circulant_injective); it uses the standard library's finite-index bounds and the existing matrix definition. It does not depend on decidable equality of coefficients.

`Negacyclic.Involution.conjugate` fixes the constant coefficient and reverses and negates the remaining coefficients. `conjugate-involutive` proves that applying it twice gives the original vector coefficientwise, for every length, using the standard library's `Data.Fin.Properties.opposite-involutive`. This implements the coefficient action expected from substituting `X⁻¹` in a negacyclic quotient. Compatibility with multiplication and the matrix transpose remains to be proved. The example computes the action on four integer coefficients.
`conjugate-cong` respects coefficientwise ring equality, and `conjugate-injective` derives injectivity from the involution law.
