# Negacyclic multiplication matrices

`Negacyclic.Matrix` represents multiplication by a fixed coefficient vector `b` as a matrix. For a commutative ring, vector length `n`, and coefficient normalizer `nf` satisfying `nf x ≈ x`, theorem `correct` states, for every `i : Fin n`,

```
apply (matrix b) a i ≈ lookup (mul a b) i
```

The relation is the ring's equivalence, not necessarily propositional equality. The proof uses the existing convolution sum and negacyclic reduction from `Polynomial.Negacyclic`. `Negacyclic.Examples` evaluates one integer matrix-vector entry. The modules use `--safe --without-K`.

For example, modulo `X⁴ + 1`, multiplication of `1 + X³` by `1 + 2X` has constant coefficient `−1`: the `2X⁴` term contributes `−2` to the constant coefficient. The example computes this entry by reduction.

`Negacyclic.Entry` computes the entries: for $i,j<n$, `lower` gives $M_{ij}=b_{i-j}$ when $j\le i$ and `upper` gives $M_{ij}=-b_{n+i-j}$ when $i<j$. Consequences:

| Agda | Mathematical content |
|---|---|
| `transpose-conjugate : ∀ {n} (b : Vec Carrier n) (i j : Fin n) → matrix (conjugate b) i j ≈ matrix b j i` | $M(b)^{\mathsf T}=M(\bar b)$, where $\bar b=(b_0,-b_{n-1},\dots,-b_1)$ is the image of $b$ under $X\mapsto X^{-1}=-X^{n-1}$. |
| `diagonal`, `trace-matrix : ∀ {n} (b : Vec Carrier n) → trace (matrix b) ≈ n × at b 0` | Every diagonal entry is $b_0$, so $\operatorname{tr}M(b)=n\,b_0$. |

For cyclic matrices the transpose statement is Mathlib's [`Matrix.transpose_circulant`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Circulant.html#Matrix.transpose_circulant); the negacyclic case adds the sign of the wrap. `Negacyclic.Examples` checks row 0 of $M(1+2X+3X^2+4X^3)$, one transposed entry and the trace $4$ by `refl`.

The related ring setting is described in Lyubashevsky, Peikert and Regev, [On Ideal Lattices and Learning with Errors over Rings](https://doi.org/10.1145/2535925), Section 2. This implementation is an independent constructive formulation, not a port of a named theorem from that paper. Matrix agreement is an algebraic correctness result; it is not a cryptographic security proof.

`Negacyclic.Gram.gram` is the matrix of column inner products of `matrix b`. The theorem `gram-symmetric` proves its symmetry over a commutative ring, including rings with a nontrivial equality relation. For `b = 1 + 2X` at length four, `Negacyclic.Examples.gram-example` computes its first diagonal entry as `5`. This is a general Gram symmetry fact, not yet an autocorrelation or trace formula.

`Negacyclic.Faithful.first-column` proves that column zero of the multiplication matrix recovers every coefficient when the length is positive. Consequently, `injective` shows that pointwise equivalent matrices have coefficientwise equivalent vectors, including the empty vector. This is a constructive negacyclic counterpart of Mathlib's [`Matrix.Fin.circulant_injective`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Circulant.html#Matrix.Fin.circulant_injective); it uses the standard library's finite-index bounds and the existing matrix definition. It does not depend on decidable equality of coefficients.

`Negacyclic.Involution.conjugate` fixes the constant coefficient and reverses and negates the remaining coefficients. `conjugate-involutive` proves that applying it twice gives the original vector coefficientwise, for every length, using the standard library's `Data.Fin.Properties.opposite-involutive`. This is the coefficient action of substituting $X^{-1}$ in the negacyclic quotient; `transpose-conjugate` above relates it to the matrix transpose. Compatibility with multiplication, $\overline{ab}=\bar a\,\bar b$, is not proved. The example computes the action on four integer coefficients.
`conjugate-cong` respects coefficientwise ring equality, and `conjugate-injective` derives injectivity from the involution law.

`Negacyclic.Change` relates two coefficient rings through a ring homomorphism $f$ (the standard library's `IsRingHomomorphism`): `matrix-map` gives $M(f(b))=f(M(b))$ entrywise and `apply-map` gives $M(f(b))\,f(a)=f(M(b)\,a)$. Reduction $\mathbb Z\to\mathbb Z/q$ is the typical instance.

`Negacyclic.Spectrum.eval-product` states that evaluation at a root $x$ of $X^n+1$ sends $M(b)\,a$ to $b(x)\,a(x)$. Applied to all roots, as in a number-theoretic transform or the CRT decomposition of agda-polynomial-algebra's `Polynomial.CRT`, the evaluation map sends $M(b)$ to the diagonal matrix of the values $b(x_k)$. The proof composes `correct` with `negacyclic-mul-eval`.

`Negacyclic.Gram.gram-product` rewrites the Gram matrix as $M(b)^{\mathsf T}M(b)=M(\bar b)\,M(b)$ using `transpose-conjugate`. The further identity $M(\bar b)M(b)=M(b\bar b)$, which makes the Gram matrix the multiplication matrix of the autocorrelation $b\bar b$, needs $M$ to be multiplicative; associativity of the negacyclic product is not yet proved, so this remains open.

# Intertwining bounds

`Intertwining.Bound.defect-bound` states, for an $(R,S)$-bimodule $M$, contractions $a\in R$, $b\in S$ ($\lVert a\rVert,\lVert b\rVert\le1$), and coefficient vectors with $p_k w=w q_k$,

$$\lVert p(a)\,w-w\,q(b)\rVert\le\Bigl(\sum_k k\lVert q_k\rVert\Bigr)\lVert a w-w b\rVert .$$

Norms take values in any commutative semiring $V$ with a preorder for which $+$ and $\cdot$ are monotone on all of $V$, such as ℕ or the non-negative rationals or reals. The record `Norms` lists the laws used: the triangle inequality, $\lVert0\rVert\le0$, and submultiplicativity of the ring product on $S$ and of both actions on $M$. The proof is an induction along Horner's scheme on `Polynomial.Perturbation.eval-defect` of agda-polynomial-algebra; `l1` is $\sum_k\lVert q_k\rVert$ and `eval-bound` gives $\lVert q(b)\rVert\le$ `l1`. No real numbers are needed: the bound is computed in $V$.

This is Lean's [`norm_aeval_intertwine`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Blocks.lean#L237) of Anthropic's formalization of [A counterexample to the invariant subspace problem on ℓ²](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf), generalized from continuous linear maps of complex normed spaces and complex coefficients to bimodules and abstract norm values. The Lean theorem takes $q=p$ with complex coefficients, for which $p_kW=Wp_k$ holds because $W$ is linear.

`Intertwining.Examples` instantiates the bound for ℤ as a bimodule over itself with the absolute value into ℕ. For $p=1+2X+5X^3$, $a=-1$, $b=1$ and $w=3$ it computes the weight $17$ and the defects $-42$ and $-6$ by `refl`, and obtains $42\le17\cdot6$ from `defect-bound`.

# Matrices and certified equivalence

[Matrix/Base.agda](src/Matrix/Base.agda) represents an $m\times n$ matrix over a semiring as a function `Fin m → Fin n → Carrier`, with entrywise equality `_≋_`, the product `_·_`, the identity `I` (Kronecker delta by recursion on both indices) and the transpose. `·-assoc`, `·-identityˡ` and `·-identityʳ` are the monoid laws of the product; the proofs use the standard library's `∑-comm` and `*-distribˡ-sum`.

[Matrix/Block.agda](src/Matrix/Block.agda), over a commutative ring, applies a 2×2 block $G=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ to two rows $p\ne q$ (`rows`) or two columns (`cols`). Swaps, adding a multiple of one row to another, sign changes and Bézout steps are blocks.

| Agda | Mathematical content |
|---|---|
| `rows-natural : rows G p q (A · B) ≋ rows G p q A · B` | A row operation is left multiplication by `rows G p q I`. |
| `cols-natural : cols G p q (A · B) ≋ A · cols G p q B` | A column operation is right multiplication by `cols G p q I`. |
| `rows-compose`, `cols-compose` | For $p\ne q$, applying $G$ then $H$ applies the block product $HG$. |
| `rows-inverse`, `cols-inverse` | If $HG=1$, then $H$ undoes $G$. |
| `scale-rows`, `scale-cols` | Multiplication of one row or column by $u$; `scale-rows-inverse` undoes it when $vu=1$. |

[Matrix/Equivalence.agda](src/Matrix/Equivalence.agda) packages the certificates. A `RowOp m` is an operation on matrices with $m$ rows, together with its inverse, that commutes with right multiplication; `as-product` shows it is left multiplication by `act I`, and `row-invertible` that this matrix is invertible. `ColOp` is the column version. Block operations (`block-row`, `block-col`, from a `Pair` of mutually inverse blocks) and scalings by a unit (`scale-row`, `scale-col`) are instances.

| Agda | Mathematical content |
|---|---|
| `Invertible U` | A matrix with a two-sided inverse; closed under products (`invertible-·`). |
| `RowEquivalent A B` | $UA=B$ with $U$ invertible; `row-step` applies a `RowOp` to $B$ and the same operation to $U$. |
| `Equivalent A B` | $UAV=B$ with $U,V$ invertible; `eq-row-step`, `eq-col-step`. |
| `span-to`, `span-from` | Row-equivalent matrices have the same row lattice $\{c^{\mathsf T}A\}$ (`RowSpan`). |

[Matrix/Corner.agda](src/Matrix/Corner.agda) handles the block matrix `corner x A` $=\begin{pmatrix}x&0\\0&A\end{pmatrix}$: `corner-·` multiplies blocks, and `corner-equivalent` lifts $UAV=B$ to $\operatorname{diag}(1,U)\operatorname{diag}(x,A)\operatorname{diag}(1,V)=\operatorname{diag}(x,B)$. The sweeps `sweep-row q` and `sweep-col q` add $q_i$ times row (column) $0$ to row (column) $1+i$; they are `RowOp` and `ColOp` instances with inverse $-q$.

Inverses are never computed by division: each operation carries its inverse block, and the inverse of a product is the product of inverses in reverse order.

# Integer linear algebra

[Integer/Bezout.agda](src/Integer/Bezout.agda) implements the extended Euclidean algorithm. `bezout-of a b : Bezout a b` returns $g\ge0$, cofactors $a',b'$ and coefficients $s,t$ with $a=g\,a'$, $b=g\,b'$ and $s\,a'+t\,b'=1$; hence $g=sa+tb$ divides $a$ and $b$ and is divisible by every common divisor. The recursion $(m,n)\mapsto(n,m\bmod n)$ on magnitudes is structural in a bound `fuel` with the invariant $n<\text{fuel}$, so it is total and evaluates by `refl`. The coefficients are those of the classical algorithm, Knuth, *TAOCP* vol. 2, §4.5.2, Algorithm X.

[Integer/Operations.agda](src/Integer/Operations.agda) gives the integer instances of `Matrix.Equivalence.Pair`: the Bézout block $\begin{pmatrix}s&t\\-b'&a'\end{pmatrix}$ with inverse $\begin{pmatrix}a'&-t\\b'&s\end{pmatrix}$, which sends $(a,b)$ to $(g,0)$ (`bezout-top`, `bezout-bottom`); elimination $\begin{pmatrix}1&0\\-q&1\end{pmatrix}$; row addition; the swap; and the unit $-1$. [Integer/Examples.agda](src/Integer/Examples.agda) computes $\gcd(12,-18)=6=(-1)\cdot12+(-1)\cdot(-18)$ by `refl`.
