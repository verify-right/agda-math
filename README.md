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

## Smith normal form

[Integer/Smith.agda](src/Integer/Smith.agda) computes the Smith normal form of an integer matrix of any shape and rank.

| Agda | Mathematical content |
|---|---|
| `Smith D` | $D$ is `corner` $(d_1)$ (`corner` $(d_2)$ (…)) followed by a zero block: the diagonal entries $d_1,\dots,d_r$ are positive and each divides every entry of the block after it, so $d_1\mid d_2\mid\dots\mid d_r$. |
| `smith : ∀ {m n} (A : Matrix m n) → Result A` | Returns $D$, an `Equivalent A D` certificate $UAV=D$ with $U$, $V$ and their inverses, and a proof of `Smith D`. |
| `off-diagonal : Smith A → ∀ i j → toℕ i ≢ toℕ j → A i j ≡ + 0` | The Smith form is diagonal. |

The algorithm moves a nonzero entry to position $(0,0)$ by swaps. While the pivot $p$ fails to divide an entry of its column, of its row, or (after both are cleared) of the remaining block, it applies a Bézout step, which replaces $p$ by $\gcd$ of $p$ and that entry; then $|\gcd|<|p|$ (`smaller`). The loop is structural in a bound on $|p|$, so `smith` is total, and it recurses on the lower block. When $p$ divides everything, sweeps clear its row and column and a sign change makes it positive. Divisibility passes to $UD'V$ by `∣-sandwich`. Correctness is proved for every input; termination is by structural recursion.

Mathematical source: H. J. S. Smith, *On systems of linear indeterminate equations and congruences*, Phil. Trans. R. Soc. 151 (1861), 293–326; the elimination is the standard one, e.g. H. Cohen, *A Course in Computational Algebraic Number Theory*, §2.4.4, Algorithm 2.4.14. Anthropic's `QL.LinAlg.Smith` (`smith_spec` in [Rectangular.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/LinAlg/Smith/Rectangular.lean)) proves existence through Hermite normal forms and Mathlib's `finrank`; the Agda algorithm is an independent constructive counterpart, not a port.

[Integer/Examples.agda](src/Integer/Examples.agda) checks by `refl`: $\begin{pmatrix}2&4&4\\-6&6&12\\10&-4&-16\end{pmatrix}\sim\operatorname{diag}(2,6,12)$ (the example of the Wikipedia article *Smith normal form*); $\operatorname{diag}(2,3)\sim\operatorname{diag}(1,6)$; the rank-one $2\times3$ matrix $\begin{pmatrix}2&4&6\\4&8&12\end{pmatrix}\sim\begin{pmatrix}2&0&0\\0&0&0\end{pmatrix}$; the singular $\begin{pmatrix}4&6\\6&9\end{pmatrix}\sim\operatorname{diag}(1,0)$; and a zero matrix.

## Hermite normal form

[Integer/Hermite.agda](src/Integer/Hermite.agda) computes the row-style Hermite normal form of an integer matrix of any shape and rank, using row operations only.

| Agda | Mathematical content |
|---|---|
| `Hermite H ps` | $H$ is in row echelon form with pivot list `ps`. Each pivot is positive, the entries below it are zero, and the entries above it lie in $[0,\text{pivot})$. |
| `hermite : ∀ {m n} (A : Matrix m n) → Result A` | Returns $H$, a `RowEquivalent A H` certificate $UA=H$ with $U$ invertible over $\mathbb Z$, and a proof of `Hermite H (pivots …)`. Because $U$ is invertible, $A$ and $H$ have the same row lattice (`span-to`, `span-from`). |
| `reduce-row` | Given $H$ in Hermite form and a row $r$, finds $c$ such that $r+\sum_i c_i H_i$ is reduced against the pivots of $H$. |

The algorithm clears column 0 below row 0 by Bézout row steps (`clear`) and makes the top entry nonnegative. If the top entry is zero, the whole column is zero, and the algorithm recurses on the remaining columns (`drop-lift`). Otherwise it recurses on the lower block (`lower-lift`) and reduces row 0 against the result in one `gather-row` step. Each step is structural recursion on the matrix size, so `hermite` is total. The certificate and the normal form are proved for every input.

Uniqueness of the Hermite form is not proved. Mathematical source: C. Hermite, *Sur l'introduction des variables continues dans la théorie des nombres*, J. reine angew. Math. 41 (1851), 191–216; the algorithm follows Cohen, *A Course in Computational Algebraic Number Theory*, §2.4.2. Anthropic's `QL.LinAlg.Hermite` defines the Hermite form noncomputably; the Agda version is a constructive counterpart, not a port.

[Integer/Examples.agda](src/Integer/Examples.agda) checks by `refl`, against an independent Python reference, a full-rank $3\times3$ matrix, $\begin{pmatrix}2&3\\4&5\end{pmatrix}\mapsto\begin{pmatrix}2&0\\0&1\end{pmatrix}$, a singular matrix, a rank-one $2\times3$ matrix and a $2\times3$ matrix with a zero first column.

[Integer/Kernel.agda](src/Integer/Kernel.agda) reads integer kernel vectors off the Hermite form of $A^{\mathsf T}$. If $UA^{\mathsf T}=H$ and row $i$ of $H$ is zero, then row $i$ of $U$ satisfies $Au_i=0$ (`in-kernel`). That these vectors span the integer kernel is not proved: it needs linear independence of the nonzero rows of $H$. The examples give $(-3,2)$ for $\begin{pmatrix}4&6\\6&9\end{pmatrix}$, two vectors for the rank-one $2\times3$ matrix, and none for a full-rank matrix.

## Gram–Schmidt over the rationals

[Lattice/GramSchmidt.agda](src/Lattice/GramSchmidt.agda) orthogonalizes a family $b_0,\dots,b_{k-1}$ without square roots:
$$b^*_i=b_i-\sum_{j<i}\mu_{ij}b^*_j,\qquad \mu_{ij}=\frac{\langle b_i,b^*_j\rangle}{\langle b^*_j,b^*_j\rangle},$$
with $\mu_{ij}=0$ when $\langle b^*_j,b^*_j\rangle=0$. The ring needs a decidable zero test and inverses of nonzero elements (`Division`). The vectors need a symmetric form that is linear in the first argument (`Form`).

| Agda | Statement |
|---|---|
| `reduce-orthogonal` | If $c$ is pairwise orthogonal, then $u-\sum_j \mu_j c_j$ is orthogonal to every $c_l$. |
| `orthogonal : Anisotropic → ∀ b → Orthogonal (gram-schmidt b)` | Gram–Schmidt vectors are pairwise orthogonal when $\langle c,c\rangle=0$ implies $\langle u,c\rangle=0$. |
| `dot n : Form (Fin n → Carrier)` | The standard dot product over any commutative ring. |
| `anisotropic` ([Lattice/Rational.agda](src/Lattice/Rational.agda)) | Over $\mathbb Q$, $\sum_i c_i^2=0$ forces $c=0$. |
| `orthogonal-ℚ`, `gram`, `covolume²` | Orthogonality over $\mathbb Q^n$, the Gram matrix $\langle b_i,b_j\rangle$, and $\prod_i\lVert b^*_i\rVert^2$. |

The identity $\prod_i\lVert b^*_i\rVert^2=\det(\text{Gram})$ is not proved; the library has no determinant. [Lattice/Examples.agda](src/Lattice/Examples.agda) checks it by `refl` on a $2\times2$ and a $3\times3$ integer basis ($\det^2 = 1$ and $9$), along with a dependent family, where $b^*_1=0$.

Anthropic's `QL.Lattice.Reduce` works with Gram matrices over a field and defines `gsSq` and `gsMu` from them; the Agda module computes the vectors themselves and is a constructive counterpart, not a port.

## LLL reduction

[Lattice/LLL.agda](src/Lattice/LLL.agda) states the Lenstra–Lenstra–Lovász conditions with $\delta=3/4$ for the rows $b_0,\dots,b_{k-1}$ of an integer matrix, computing $\mu_{ij}$ and $\lVert b^*_i\rVert^2$ exactly over $\mathbb Q$.

| Agda | Statement |
|---|---|
| `SizeReduced B` | $\lvert\mu_{ij}\rvert\le\tfrac12$ for $j<i$. |
| `Lovász B` | $\tfrac34\lVert b^*_i\rVert^2\le\lVert b^*_{i+1}\rVert^2+\mu_{i+1,i}^2\lVert b^*_i\rVert^2$. |
| `is-lll? : Dec (IsLLL B)` | The conditions are decidable. |
| `size-step`, `swap-step` | $b_i\leftarrow b_i-\operatorname{round}(\mu_{ij})\,b_j$ and $b_i\leftrightarrow b_{i+1}$, as row operations with inverses. |
| `lll : ℕ → (B : Matrix k n) → Result B` | Repairs at most `fuel` violations. Returns $C$, a certificate $UB=C$ with $U$ invertible over $\mathbb Z$ (so $B$ and $C$ span the same lattice), and either `reduced p` with `p : IsLLL C` or `out-of-fuel`. |

**Guarantees.**
- Proved: soundness. A `reduced` answer carries a proof that $C$ is LLL-reduced, and every answer carries a unimodular certificate.
- Not proved: that some amount of fuel suffices. In the textbook algorithm this follows from the potential $\prod_i\prod_{j\le i}\lVert b^*_j\rVert^2$, which a swap multiplies by less than $3/4$ and size reduction leaves unchanged. `lll` is therefore a certified, fuel-bounded procedure, not a verified total LLL algorithm.

Anthropic's `QL.Lattice.Reduce.LLL` proves the potential decrease (`pot_nbSwap_lt`) and the lower bound `one_le_pot` for Gram matrices over ordered fields; porting them would give a fuel bound.

Mathematical source: A. K. Lenstra, H. W. Lenstra Jr., L. Lovász, *Factoring polynomials with rational coefficients*, Math. Ann. 261 (1982), 515–534, [doi:10.1007/BF01457454](https://doi.org/10.1007/BF01457454). [Lattice/LLLExamples.agda](src/Lattice/LLLExamples.agda) reduces $\begin{pmatrix}1&1&1\\-1&0&2\\3&5&6\end{pmatrix}$ to rows $(0,1,0),(1,0,1),(-1,0,2)$ in six steps, and $\begin{pmatrix}201&37\\1648&297\end{pmatrix}$ to rows $(1,32),(40,1)$ in four, by `refl`. With five steps the first example reports `out-of-fuel`.

## Finite probability

A finite measure on $\{0,\dots,n-1\}$ is a weight vector $w:\mathrm{Fin}\,n\to R$ over a commutative semiring $R$. A Markov kernel is a matrix $K:\mathrm{Fin}\,n\times\mathrm{Fin}\,m\to R$. With nonnegative rational weights of total $1$, $w$ is a probability distribution; with natural-number weights, it counts outcomes.

[Probability/Weights.agda](src/Probability/Weights.agda) defines $E_w[f]=\sum_i w_if(i)$, bind $(w\gg\!= K)_j=\sum_i w_iK_{ij}$, kernel application $(K\triangleright f)_i=E_{K_i}[f]$, point masses `pure`, deterministic kernels, pushforward `map` and events `Pr`. These are products of row vectors, matrices and column vectors in [Matrix/Base.agda](src/Matrix/Base.agda), so the laws are matrix laws:

| Agda | Statement | From |
|---|---|---|
| `E-bind` | $E_{w\gg= K}[f]=E_w[K\triangleright f]$ | `·-assoc` |
| `bind-pure`, `bind-unit`, `bind-assoc` | monad laws, pointwise | `·-identityˡ`, `·-identityʳ`, `·-assoc` |
| `E-map`, `map-∘`, `Pr-map` | pushforward along functions | `delta-left` |
| `extensional` | equal expectations imply equal weights | `delta-right` |
| `E-+`, `E-scale`, `E-weights` | linearity in $f$ and in $w$ | |
| `E-permute` | invariance under a permutation of outcomes | stdlib `sum-permute` |
| `E₂-⊗`, `first-⊗` | product weights and marginals | |

[Probability/Order.agda](src/Probability/Order.agda) assumes only an order compatible with $+$ and with multiplication by nonnegative elements (`Ordered`), so its results hold for both counts and probabilities: `E-mono`, `Pr-mono`, `union-bound` ($\Pr[A\lor B]\le\Pr[A]+\Pr[B]$), `union-bound-many` ($\Pr[\exists k.A_k]\le\sum_k\Pr[A_k]$), and Markov's inequality `markov` in the form $a\cdot\Pr[A]\le E[f]$ when $f\ge0$ and $f\ge a$ on $A$. None of them assumes independence.

[Probability/Rational.agda](src/Probability/Rational.agda) instantiates this for $\mathbb Q$:
- `Distribution`, with point masses and `bind` for stochastic kernels;
- `pushforward` and `uniform`, with `uniform-Pr`: $\Pr[A]=|A|/n$;
- `variance` and Chebyshev's inequality `chebyshev`: $a^2\Pr[|f-E f|\ge a]\le\operatorname{Var}f$.

[Probability/Distance.agda](src/Probability/Distance.agda) defines $\operatorname{SD}(w,v)=\tfrac12\sum_i|w_i-v_i|$ and proves:
- `SD-triangle`;
- `event-bound`: $|\Pr_w[A]-\Pr_v[A]|\le\operatorname{SD}(w,v)$ for equal totals;
- `SD-data-processing`: $\operatorname{SD}(wK,vK)\le\operatorname{SD}(w,v)$ for every stochastic $K$, including pushforward;
- `coupling-bound`: $\operatorname{SD}(w,v)\le\Pr_C[i\ne j]$ for any `Coupling` $C$ of $w$ and $v$.

The corresponding Mathlib-based Lean statements are Anthropic's `QL.Prob.Pmf.Tv` (`tv_triangle`, `abs_pr_sub_le_tv`, `tv_map_le`) and `QL.Prob.Pmf.Inequalities` (`mul_pr_le_ex`) in [formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Prob), stated there for real-valued PMFs. The Agda versions are finite, rational and computable, and are independent proofs rather than ports. [Probability/Examples.agda](src/Probability/Examples.agda) computes a die, a pushforward, an SD value and a two-step expectation by `refl`.

### Fixed-weight vectors and the hypergeometric distribution

[Probability/FixedWeight.agda](src/Probability/FixedWeight.agda) works with binary vectors $v:\mathrm{Fin}\,n\to\mathrm{Bool}$ and their enumeration `vectors n`, a list of all $2^n$ vectors. Let $A$ have $a$ ones and $m$ zeros.

| Agda | Statement |
|---|---|
| `hypergeometric` | $\lvert\{v : \lvert v\rvert=j+k,\ \lvert A\wedge v\rvert=j\}\rvert=\binom aj\binom mk$ |
| `fixed-weight-count` | there are $\binom nb$ vectors of weight $b$ |
| `by-common` | partition by the overlap: $\lvert\{v:\lvert v\rvert=b,\ f(\lvert A\wedge v\rvert)\}\rvert=\sum_{j\le b}[f(j)]\,\lvert\{v:\lvert v\rvert=b,\ \lvert A\wedge v\rvert=j\}\rvert$ |
| `odd-overlap` | $\lvert\{v:\lvert v\rvert=b,\ \lvert A\wedge v\rvert\text{ odd}\}\rvert=\sum_{j\le b,\ j\text{ odd}}\binom aj\binom m{b-j}$ |
| `choose≡C` | the Pascal-recursive `choose` agrees with stdlib's `_C_` |

So for $v$ uniform among vectors of weight $b$, $\Pr[\lvert A\cap v\rvert=j]=\binom aj\binom{n-a}{b-j}/\binom nb$. The proofs split on the first coordinate and use Pascal's rule; they do not enumerate. The right-hand sides are binomial sums that can be evaluated for cryptographic $n$. [Probability/Examples.agda](src/Probability/Examples.agda) checks the counts for $n=6$, $a=b=3$ against the enumeration by `refl`.

## Key-encapsulation mechanisms

[KEM/Base.agda](src/KEM/Base.agda) defines a KEM as `keygen`, `encaps` and `decaps` with explicit seeds and coins, following the KeyGen/Encaps/Decaps syntax of [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203) and [RFC 9958](https://www.rfc-editor.org/rfc/rfc9958) §9. `Correct s c` says decapsulation returns the encapsulated key. The modules prove correctness and failure bounds only; they model no security property.

| Agda | Statement |
|---|---|
| `KEM.Hybrid.hybrid` | parallel hybrid with ss = Combiner(ss₁, ss₂, ct₁, ct₂, pk₁, pk₂), the inputs RFC 9958 §9.1–9.2.2 asks the combiner to bind |
| `KEM.Hybrid.correct` | the hybrid is correct wherever both components are, for every combiner |
| `KEM.Failure.Bounds.failure-bound` | if a KEM is correct outside an event, its failure mass is at most that event's mass |
| `KEM.Failure.Bounds.hybrid-failure` | Pr[hybrid fails] ≤ Pr[first fails] + Pr[second fails], for any dependence between the components |

The combiner is a parameter. RFC 9958 does not fix one; concrete combiners and their security are the subject of [draft-irtf-cfrg-hybrid-kems](https://datatracker.ietf.org/doc/draft-irtf-cfrg-hybrid-kems/). Failure bounds hold for weights in any ordered semiring, so they cover both counts (ℕ) and probabilities (ℚ). [KEM/Examples.agda](src/KEM/Examples.agda) runs a toy hybrid with no security.
