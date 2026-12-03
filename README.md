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

# Intertwining bounds

`Intertwining.Bound.defect-bound` states, for an $(R,S)$-bimodule $M$, contractions $a\in R$, $b\in S$ ($\lVert a\rVert,\lVert b\rVert\le1$), and coefficient vectors with $p_k w=w q_k$,

$$\lVert p(a)\,w-w\,q(b)\rVert\le\Bigl(\sum_k k\lVert q_k\rVert\Bigr)\lVert a w-w b\rVert .$$

Norms take values in any commutative semiring $V$ with a preorder for which $+$ and $\cdot$ are monotone on all of $V$, such as ℕ or the non-negative rationals or reals. The record `Norms` lists the laws used: the triangle inequality, $\lVert0\rVert\le0$, and submultiplicativity of the ring product on $S$ and of both actions on $M$. The proof is an induction along Horner's scheme on `Polynomial.Perturbation.eval-defect` of agda-polynomial-algebra; `l1` is $\sum_k\lVert q_k\rVert$ and `eval-bound` gives $\lVert q(b)\rVert\le$ `l1`. No real numbers are needed: the bound is computed in $V$.

This is Lean's [`norm_aeval_intertwine`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Blocks.lean#L237) of Anthropic's formalization of [A counterexample to the invariant subspace problem on ℓ²](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf), generalized from continuous linear maps of complex normed spaces and complex coefficients to bimodules and abstract norm values. The Lean theorem takes $q=p$ with complex coefficients, for which $p_kW=Wp_k$ holds because $W$ is linear.

`Intertwining.Examples` instantiates the bound for ℤ as a bimodule over itself with the absolute value into ℕ. For $p=1+2X+5X^3$, $a=-1$, $b=1$ and $w=3$ it computes the weight $17$ and the defects $-42$ and $-6$ by `refl`, and obtains $42\le17\cdot6$ from `defect-bound`.
