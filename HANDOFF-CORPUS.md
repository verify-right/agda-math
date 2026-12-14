# Handoff: constructive corpus ports (branch `tmp`)

Uncommitted research handoff. Quest: QUEST-MATH-CORPUS (file absent; CORPUS-SOURCES.md used
as the source list), with priority on modules removed from google-deepmind/formal-papers in
658b2fb (read at e40841e338ca701766205118b02a9f4339ceef94).

## Revisions

- Base: `406722d`. Tip: see `git log -1 tmp` (61 commits after base; tip `b060127` at the time of writing).
- Agda 2.9.0, standard-library 2.4.
- agda-polynomial-algebra `fe8875a01f69a644660c98b1a03e9c0435554700` (used by `Multilinear.EqKernel`).
- agda-probability `5342b924664a9eefa775dbe1d997412e522e19ef` (Matrix.Base / Matrix.Ring).
- Sources: formal-papers `e40841e…`, Mathlib `35ec9f9683d3b0b7779e3c3cad1eee404e19498b`,
  TauCeti `e84b508324fd0391cea732ce74fb4c3d597edc83`, CompPoly `5f57cef68c7b46332f66be491109c697ab51aa0d`.

All modules use `--safe --without-K`; no postulates, holes or TERMINATING pragmas. Every
module and example type-checks with `agda <file>` (empty output). Each module header records
exact provenance and whether it is a direct port, specialization, generalization or related result.

## Modules (by area)

Coding theory (binary unless noted)
- `Codes.Plotkin` — `pairs-lower`, `pairs-upper`, `plotkin`, `plotkin-size`.
- `Codes.Singleton` — `distinct-bound`, `front-distinct`, `singleton`.
- `Codes.UniqueDecoding` — `dist-triangle`, `balls-disjoint`.
- `Codes.DecodingRadius` — `mid-left`, `mid-sum`, `decoder-distance` (converse of `balls-disjoint`).
- `Codes.HammingBound` — `ball-volume`, `vol-binomial`, `hamming-bound`.
- `Codes.GilbertVarshamov` — computed greedy `code`, `greedy-far`, `greedy-covers`, `gilbert-varshamov`.
- `Codes.ReedMuller` — RM(r,m) by (u | u+v); `minimum-weight`, `linear`, `minimum-distance`.
  Related result: the source defines RM by evaluation; equivalence not proved.
- `Codes.Kraft` — `kraft` (prefix-free ⇒ Σ 2^(L−|c|) ≤ 2^L).
- `Codes.Constacyclic`, `Lee.Weight`, `Lee.BallVolume` (Delannoy recurrence, symmetry; V is
  defined by slicing, bijection with lattice points not formalized), `Lee.QuaternaryGray`.
- `Bits.Chessboard` — syndrome flips, `reach`, `reach-unique`, `decode-correct` (extended Hamming).
- `Deletion.VarshamovTenengolts`, `Deletion.VTCommonSubsequence` (`vt-lcs`, `vt-indel`).
- `Prefix.SelfDelimiting`, `Prefix.Elias` (γ, δ), `Words.PrefixCode`.

Boolean functions / bits
- `Bits.GrayCode`, `Bits.Xor`, `Bits.Walsh` (orthogonality, inversion, Plancherel, XOR
  convolution, inner-product bent spectrum), `Bits.Dyadic`, `Boolean.APN`.

Words
- `Words.IndelDistance` — `indel-lcs`, `indel-comm`, `indel-zero`, `witness`, `lcs-maximal`.

Cryptography
- `Secret.Shamir` — `share-+`, `share-*`, `reconstruct-correct`, privacy bijection
  `mask-shares`/`mask-unique` (reuses `Polynomial.Newton`; PMF statement not formalized).
- `Secret.PerfectSecrecy` — `key-bound` (possibilistic Shannon bound), `ciphertext-bound`,
  `OneTimePad.otp-correct`/`otp-unique`.
- `Secret.Beaver` — `beaver`, `locals-sum`, `beaver-shares`, `open-involutive`
  (uniform-law statement not formalized).
- `Boolean.Planar` — derivative calculus, `D-cocycle`, `Square.square-inverseˡ/ʳ`,
  `CharacteristicTwo.char-two-collision`.
- `Boolean.SymmetricWeight` — `esymm-bits` (e_d(x) = C(|x|, d)), `lucas-even`
  (C(n, 2k) ≡ C(⌊n/2⌋, k) mod 2), `esymm-digit` (e_{2ʲ} mod 2 = j-th bit of the weight),
  `choose-C` (Pascal binomial = stdlib `_C_`).
- `Multilinear.Sumcheck` — `completeness`, `soundness` (bad-event form), `Lines.lines-meet-once`.
- `Catalytic.Registers`, `Catalytic.Product` — transparent register programs, `computes-mul`.
- `Bits.WalshShift`, `Bits.WalshAffine` — shift/modulation, `χ-affine`.
- `Deletion.VTComplement` — `complement-syndrome`.

Words / combinatorics on words
- `Words.Supersequence` (`scs-length`, `scs-shortest`), `Words.Levi` (`commute→powers`).

Number theory / combinatorics
- `Josephus.BackwardStep`, `Numeral.MixedRadix`, `AdditionChain.Base` (binary method,
  monoid exponentiation semantics), `Rational.CalkinWilf` (`node-injective`, `node-path`),
  `Rational.SternDiatomic` (`fusc-even`, `fusc-odd`, `node-fusc`, `fusc-mersenne`, `fusc-power`, `fusc-coprime`,
  `fusc-onto-coprime`; fusc by structural recursion on `ℕᵇ` with a 3-value window),
  `Permutation.Chebyshev` (`dist-right-invariant`), `Matrix.Strassen`.

Algebra / matrices / misc
- `Matrix.Kronecker`, `Matrix.KroneckerVec`, `Matrix.Trace`, `Matrix.BlockFlatten`,
  `Matrix.AcceptReject`, `Ring.Nilpotent`, `Group.Orthomorphism`, `Graph.RotationMap`,
  `Combinatorics.SubsetRank`, `Search.First`, `DiscreteLog.BabyStepGiantStep`,
  `Multilinear.EqKernel` (CompPoly `eval_mle_eq_eval`, `eqTilde_eq_prod`, `eqTilde_append`).

## Next candidates (removed modules, e40841e)

- `InformationTheory/Coding/ConstantWeightPacking.lean` (`exists_constWeight_packing_card_ge`, Gilbert bound for weight-S words): generic scan done (`Codes.GreedyPacking.packing-bound`); `GilbertVarshamov` re-derived from it (669a312, 4bb9e2a). DONE: `Codes.ExchangeProfile.profile-count` (#{y : lost=i, gained=j} = C(S,i)C(Z,j), 1fed514), `GreedyPacking.code-⊆` + member-only ball hypothesis (0b78615), `Codes.ConstantWeightGilbert.constant-weight-gilbert` (C(n,S) ≤ |code|·Σ_{i≤e} C(S,i)C(n−S,i), aa3ed5b) and `layer-size` (401a5a6). `ball-exact` (ball = cw-vol exactly, 27d9996);
  `BatchCode.lean`, `BCHCode/SyndromeDecoding.lean`.
- `Combinatorics/SetFamily/SeparatingHash/Basic.lean` (perfect/separating hash families).
- `fusc_eq_one_iff`: done, `Rational.SternDiatomicOne.one-power` (+ `positive`).
- `AdditionChain/BrauerScheme.lean`; Lyndon words (Duval).

## Not done / blockers

- Lee ball: closed form DONE (`Lee.BallClosedForm.closed-form`). Open: enumeration of lattice points (bijection with V).
- Kraft converse (constructing a prefix code from lengths), McMillan for uniquely decodable codes.
- Indel distance: optimality over indel sequences and triangle inequality.
- RM: evaluation equivalence done (`Codes.ReedMullerEvaluation`). Dimension recursion = Σ C(m,i) done (`Codes.ReedMullerDimension`). |RM| = 2^dim done: `Codes.ReedMullerSize` (encode sound, complete, injective).
- Dyadic square dichotomy over 𝔽₂ (pairing argument).
- OTP distributional counting done (`Secret.OneTimePadUniform.keys`). Shamir distributional: already covered by agda-coding-theory `Coding.Shamir.simulate-shares`/`simulate-unique` (bijection ⇒ uniform shares). Shannon entropy bound: needs logarithms; out of scope for exact ℚ. DONE: `Codes.KraftConverse.kraft-converse` (count profile [c_L..c_0], pair the longest requests into ⌈c_L/2⌉ shorter ones, recurse, split; no sorting needed). Open: McMillan for uniquely decodable codes.
- Nisan–Wigderson polynomial-graph design: essentially `Polynomial.Agreement.agreement-bound`
  reformulated; skipped as a near-alias.
- Planar functions: Dₐf bijective ⇔ balanced counting (needs finite-field counting).
- Spectral zig-zag bound (TauCeti `secondEigenvalue_zigZag_le`).

## Process notes

- One commit (`07ace8c`) included an example that failed to type-check; fixed in `737db81`.
  Cause: `agda … | grep … | head && git add` does not gate on success. Use the
  `out=$(…); [ -z "$out" ] && git add …` pattern.

## RH/GRH quest (QUEST-RH-GRH.md)

Sources pinned: lsernau/grh-lean `72fead102f663d5c7a407964a13dc0cf9d977207` (local
`~/agda_research/grh-lean`); leanprover-community/riemann-hypothesis `0238554e06aa2f729492dc42ee84ac9d552fa472`
(updated during the session; earlier reads at `c8c3fcf`); anthropics/formal-math (zeta23)
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`; TauCeti `e84b508324fd0391cea732ce74fb4c3d597edc83`.
Commits are gated on Agda's exit status (`timeout 600 agda F +RTS -M8G -RTS && git add …`).

Checked (P0):
- item 2 `Matrix.TracePower` — `pow-shift`, `trace-pow-comm`, `trace-poly-comm`.
- item 10 `Algebra.Selector` — `select-self`, `select-other` (TauCeti interpolation selector).
- item 1 `Combinatorics.InvolutionSum` — `sum-involution`, `sum-diagonal`, `side-*` lemmas.
- item 3 `Algebra.LagrangeIdentity` (`lagrange`, `weighted-variance`, `off-diagonal`),
  `Algebra.OrderedSums` (`cauchy-schwarz`, `weighted-cauchy`, `sq-sum-le`, `geometric-partial`),
  `Algebra.RationalOrder` (ℚ instance).
- item 4 `Algebra.SaturatedQuadratic` — `affine-le`, `affine-eq`, `jensen`, `Support.support-bound`.
- item 5 `Certificate.IntervalSum` — `combination-sound`, `sum-sound`, `check`, `check-sound`.
- item 6 `Certificate.GoodWitness` — `count-any`, `good-point`, `extract`, `Markov.markov-count`.
- item 8 `Matrix.DivisibilityBudget` — `product-budget`, `uniform-budget`, `^-∣`.

- item 7 `NumberTheory.Legendre` — `legendre-digits` ((p−1)L(n) + s_p(n) = n), `legendre-sum`,
  `legendre-divides` (p^L(n) ∣ n!, any base p ≥ 2). Upper bound (exact valuation) needs Euclid; not done.
- item 9 `Algebra.ResidueSum` — `power-sums`, `residue-top`, `residue-low`, `residue-extra`,
  `weight-inverse` (explicit inverses of node differences; sign lemmas not ported).

Checked (P1 and grh-lean mining):
- item 19 `Matrix.UltrametricBound` — `sum-bound`, `mulVec-bound` (abstract ultrametric value map).
- item 15 `Combinatorics.QBinomial` — `q-binomial`, `pochhammer-product`, `binom-vanish`
  (polynomial identity only; subspace counting and subspace Möbius not done).
- `Ring.NaturalSolver` — semiring solver with ℕ coefficients (needed because the stdlib
  `fromCommutativeSemiring` solver cannot normalize constant products).
- `Algebra.RangeSum` — Σ/∏ over ℕ ranges; reused by QBinomial and GeometricSum.
- `NumberTheory.GeometricSum` — `telescope`, `geom-product`, `geom-divisible`
  (grh `CoefficientInclusion.lean` `New.Selmer.pow_dvd_geom_sum`, case r = 1).

- `NumberTheory.Legendre.digit-sum-bound` (s_p(n) ≤ K(p−1) for n < p^K; grh IntegralPowerSeries).
- `NumberTheory.GeometricSum.homogenize-divides` (grh MultivariatePolynomials
  `New.exists_isHomogeneous_sub_one_dvd_sub`, specialized to graded components).
- item 11 `Fourier.CharacterSum` — `vanish`, `sum-product-vanish` (4b1185b).
- item 25 (1-D) `Algebra.AbelSummation` — `abel`, `Order.abel-nonneg` (8e007fb).
- item 24 `Sieve.LambdaSquared` — `square-expand`, `majorant`, `sieve-bound` (757f739);
  `Sieve.SubsetMoebius` — `moebius-zeta`, `zeta-moebius` (74ac7e8).
- 93b16b5: Mathlib citations pinned to 35ec9f9683d3b0b7779e3c3cad1eee404e19498b and corrected.
- item 12 `Fourier.SubgroupAverage` — `idempotent`, `character-trivial`, `character-nontrivial` (c065a1c).
- item 14 (abstract part) `Permutation.Period` — `period`, `divides⇒fixed`, `fixed⇒divides`
  (grh FrobeniusOrbits `New.root_pow_card_pow_eq_self_iff`) (9cbe6f5, 345ffdf).
- item 18 `Algebra.HasseDerivative` — `factorial-hasse` (Dⁿ = n!·Hₙ), `derivative-at-zero` (2c251a0).
- item 4 rest `Algebra.SaturatedQuadratic` — `sq-sub-ge-g`, `sum-sq-sub-ge-g` (d873461).
- item 16 `Bits.QuadraticSpectrum` — `autocorrelation`, `spectrum-square` (W_f(a)² via W(f⋆f)),
  reusing `Bits.Walsh.convolution` (e855fb6, 38913d3).
- item 21 (one coordinate) `NumberTheory.KernelCount` — `multiples`, `kernel-count`
  (#ker(x ↦ pᵉx on ℤ/pᵏ) = p^min(e,k), any p ≥ 1) (253bcb6).

- item 4 rest `Algebra.SaturatedQuadratic` — `sum-sq-diff-lower` (c = 2k specialization, e09e1a6),
  `kc`, `kc-mono` (no c ≥ 0 needed, 12dbed0). Item 4 complete.
- item 24 rest `Sieve.UnionCount` — `union-count` (#{(S,T) : S ∪ T = U} = 3^|U|, ce9e5e3).
  Halberstam–Richert reference is background only (Ch. 3, p. 97 verified; ab32c0d).
- `Algebra.RangeSum.sum-zero`, `sum-swap` (finite Fubini, c53404d).
- item 25 rest `Algebra.IteratedAbel` — `iterated-abel` (Σ w·∏fᵢ = Σ H·∏gᵢ on a d-box),
  `Order.iterated-abel-nonneg` (686d0f3). Reuses 1-D `abel` per coordinate.

- item 3 rest `Algebra.AbelBound` — `tail-bound` (Σ q·w ≤ (Σδ)·t from tails ≤ t), `prefix-bound`
  (two-sided prefix bounds B give 2B; scalar counterpart of zeta23 `norm_sum_smul_le_of_monotone`;
  weights given as nonnegative increments, 5056689).
- item 21 rest `NumberTheory.KernelCount` — `box-product`, `diagonal-kernel`
  (#ker diag(p^eᵢ) on (ℤ/pᵏ)ᵐ = ∏ p^min(eᵢ,k), 34e4d6b). Invertible row/column maps preserving
  kernel size and Smith/Hermite form not done.

- `Sieve.UnionCount` provenance changed to background citation (Halberstam–Richert Ch. 3, p. 97) (ab32c0d).
- item 3 `Algebra.AbelSummation.abel₂`, `Order.abel₂-nonneg` (second-order Abel with second tails;
  discrete counterpart of zeta23 PairCeiling/Stability `abel_ibp_second`) (3aaedec).
- `Counting.Finite` — `count`, `count-bijection`, `vectors` (counts on enumerated finite types,
  invariance under bijections via stdlib `sum-permute`) (a9ccb17).
- item 21 `Matrix.KernelInvariance` — `kernel-invariant` (#ker(UAV) = #ker A for invertible U, V
  over a finite ring encoded by Fin N) (76c218f). Related: agda-coding-theory 2cc3c3a
  `Coding.AffineFibres`, agda-probability 5342b92 `WordSums.count-permute`.
- Determinant foundations (checked existing: agda-math only 2×2; Cubical c37782b Laplace, no det-mul;
  stdlib no permutation sign):
  - `Algebra.Alternating` — alternating/symmetric functions of words, closure (ee40f3b).
  - `Matrix.Determinant.Sign` — ε (product of pairwise signs, 0 on repeated letters), insertion sort,
    `sort-alternating` (G τ = ε τ · G(sort τ)), `square-alternating`, pigeonhole `increasing-identity`,
    `ε-identity`, `pullback-increasing` (ae13646, 2aaef35, 33fe96e).
  - `Matrix.Determinant` — Leibniz-style `det`, `D-alternating`, `product-expansion`, `det-mul`,
    `det-identity`, `det-cong`, `det-row-scale`, `det-column-scale` (ebecc96, 2aaef35).
  - `Matrix.CauchyBinet` — `Multilinear`, `expansion`, `cauchy-binet` (direct port of grh
    MinorProducts `New.det_mul_eq_sum_minors`) (33fe96e).
- item 20 partial: ∏dᵢ ∣ det M from row/column divisibility certificates (`det-row-scale`,
  `det-column-scale`). Hadamard / Gram positivity need det(Mᵀ) = det M (next target: column
  alternation via letter swaps, or multilinearity of det∘ᵀ) and Gram–Schmidt.
- `Matrix.Determinant.Transpose` — `classify` (square word: repeated letter or explicit inverse, by
  search + stdlib pigeonhole), `ε-repeat`, `ε-square`, `ε-compose` (ε(ρ∘τ) = ε τ·ε ρ), `ε-inverse`,
  `det-transpose` via the kernel K(σ,τ) = [σ∘τ = id] and `box-swap` (5c0db82).
  Related: Cubical `detTransp`, Mathlib `Matrix.det_transpose`.
- item 20: `Matrix.GramDeterminant.gram` — det(AAᵀ) = Σ_S det(A^S)² (specialization of Cauchy–Binet;
  grh uses the complex form inside `New.sum_norm_det_fromCols_sq_le`) (4e24d6b).
  Hadamard skipped: needs Gram–Schmidt / positivity over an ordered field.
- `Ring.FiniteTable` — commutative rings on Fin n from tables, laws decided exhaustively
  (`ring`, `laws?`, `modular k` = ℤ/(k+1)); for examples (8522122).
  Related: agda-number-theory 616ead0 `Modular.Ring` (ℕ representatives, not a dependency).
- item 13: `Fourier.GaussSum.gauss-norm` — G(χ,ψ)·Σχ′(y)ψ(−y) = q over a finite field on Fin q with
  explicit inverses, values in any commutative ring; nontriviality/primitivity as the two vanishing
  sums (constructive counterpart of Mathlib `gaussSum_mul_gaussSum_eq_card`). Example 𝔽₃ → ℤ/7 (0f8095c).

- item 13 rest: `Fourier.GaussSum.gauss-square` — G² = χ(−1)·q for quadratic χ (Mathlib `gaussSum_sq`) (f97d7d6).
- `NumberTheory.Valuation` — `Factorization` certificates n = pᵉu, p ∤ u; `factorize`, `exponent-unique`
  (no primality), `divides⇔` (pᵏ ∣ n ⟺ k ≤ e), `multiply`/`valuation-mul` (p prime) (1bd52ba).
- item 7 rest: `NumberTheory.LegendreExact` — `split` (n! = U(n)·p^⌊n/p⌋·⌊n/p⌋!), `U-coprime`,
  `legendre-exact` (v_p(n!) = L(n)), `legendre-sharp` (p^(L+1) ∤ n!) (4267fed).
- Polynomial multiplicity via Hasse derivatives already exists in agda-polynomial-algebra fe8875a
  (`Polynomial.Hasse.taylor`, `vanishing`; `Polynomial.HasseRoot.root-factor`;
  `Polynomial.Vanishing.IntegralDomain.roots-iff-divisible`); not re-ported.

- grh GaussValuation (radius 0): `Algebra.GaussLemma.gauss-lemma` — for a prime ideal P (predicate
  record), first non-P indices a, b of f, g give (fg)(a+b) ∉ P (Mathlib `Ideal.isPrime_map_C_of_isPrime`).
  Example in ℤ/9 with P = (3) (10f5e49).
- item 23 (𝔽₂ⁿ): `Bits.PositiveType` — `quadratic-form` (2ⁿ·Σc(x)c(y)f(x⊕y) = Σ W f·(W c)²),
  `Ordered.positive-type` (nonnegative spectrum ⇒ positive type), example over ℚ (696dd62).

- Finite linear algebra: `LinearAlgebra.Elimination` — `eliminate` over a discrete field (Fin-free;
  any A with ≡, `_≟_`, explicit inverses), `Echelon`, `Fits`, `encode`/`project`/`recover`/`complete`,
  `Solve.rank-nullity` (82619f8). Generalizes agda-qec 50aa807 `LinearAlgebra.Binary.{Elimination,Kernel}`.
  `LinearAlgebra.KernelCount.kernel-count` — #ker H = q^nullity over a field on Fin q (85122b2).
  Next: subspace counting (#k-subspaces = q-binomial) via echelon shapes; item 21 over 𝔽_q.

- Chain 3 (Hadamard), done: `Matrix.Determinant.Block` (`D-shear`, `unit-first`, `det-block`; b52053a),
  `Matrix.Hadamard.hadamard-gram`/`hadamard` over ordered rings with a projection certificate (9dab941),
  `Matrix.HadamardField.projection` from antisymmetry + zero-or-unit, ℚ example (ef2aca1),
  `Matrix.Determinant.Hom.det-hom` (342ce83), `Algebra.IntegerRational` ι : ℤ → ℚ ring hom, reflects ≤,
  ℤ ordered ring (1e7f05a), `Matrix.VanishingCertificate.hadamard-ℤ`, `small-multiple`, `vanishing`
  (c653f33). Source: grh MinorProducts `New.hadamard_det_inequality` (specialization to Gram matrices);
  Mathlib `Int.eq_zero_of_abs_lt_dvd`. Open: divisibility certificates via det-hom into ℤ/N need a
  ring hom ℤ → `Ring.FiniteTable.modular`.
- Chain 1: `LinearAlgebra.ReducedEchelon.unique` (b503822; ring with 1 ≠ 0, no inverses),
  `ReducedEchelon.Shape` (ca8af6a), `ReducedEchelon.Count` RREF n k ≅ Fin [n,k]_q (3b22ddf),
  `Combinatorics.QBinomialAlternating` Σ(−1)^k q^C(k,2)[m,k] = [m=0] (7b06bca). The q-binomial theorem
  already existed (`Combinatorics.QBinomial`, 0921957). `ReducedEchelon.Existence.reduce`, `compose`,
  `form`, `canonical` (5957ce2): every family over a discrete field has an RREF with the same row space;
  equal row spaces give equal forms. `Combinatorics.QBinomialSymmetry` (`pascal′`, `diagonal`,
  `symmetric`; 6248f96), `QBinomialFlag.flag` (053cac1), `GaussianInversion.inverse`, `inversion`
  (e583643). Chain 1 complete.
- Chain 4 (general groups): `Algebra.StabilizerSum.inner-sum-sum` (grh `inner_sum_sum_eq_card_mul`; 323152c),
  `Algebra.GramKernel.gram-positive`, `product-positive` (Gram/Schur positivity; 820f560).
- grh TensorChains `exists_GL_smul_single`: `Matrix.UnitColumn.invertible`, `column`.
- QUEST item 27: `Algebra.GroupAlgebra` (`_✶_`, `assoc✶`, `identityˡ`, `identityʳ`; 62db341). Unit column: aaeddb8.
- Chain 4: subgroup character cancellation already existed (`Fourier.SubgroupAverage`).
  `Bits.QuadraticDichotomy.dichotomy` (f54c828): W_f(a)² = 2ⁿ|K| or 2W_f(a)² = 0 for quadratic q,
  from `symmetric`, `Radical.additive`, `Radical.v-shift`, translation by k ∈ K. Positive type on general groups: see `Algebra.GramKernel`.
- Chain 6: `Permutation.Period` already ports grh `FrobeniusOrbits`. Blocked: counting irreducibles needs
  𝔽_{q^n} (splitting fields), and there are no divisor sums Σ_{d∣n} yet.
- Chain 5 blocker (confirmed): agda-polynomial-algebra states polynomial equality pointwise (`eval`), so a
  degree bound Σ mult ≤ deg needs a coefficient-level division theory over integral domains first.
- Chain 5: agda-polynomial-algebra fe8875a has `Hasse.taylor`, `Hasse.vanishing`,
  `HasseRoot.root-factor`, and `Vanishing.IntegralDomain.roots-iff-divisible`. Missing: multiplicity
  root bound Σ mult ≤ deg; surjectivity from injectivity at equal dimension (Hermite existence).
- Chain 2: `Matrix.KernelInvariance` and `Integer.Smith` already existed. New: `Integer.Modular` ℤ/N for all
  N > 0 as a congruence on ℤ (`ring`, `reduce` hom, `encode`/`canonical`; 22af6ca); `Counting.Finite.count-cons`
  (head-first vector enumeration; cd5b8a0); `Integer.ModularKernel.kernel-count` #{x ∈ (ℤ/N)ⁿ : Ax ≡ 0} =
  ∏ roots(dᵢ)·N^(free) from the Smith form (868d190). `roots d = gcd(d, N)` done (42adc30).
- Chain 3 skipped item: an effective N ∣ det A certificate via ℤ → ℤ/N. `Ring.FiniteTable` checks
  ring laws only for concrete N, so the hom laws need general mod lemmas. agda-number-theory
  `Modular.Ring` may be the better target (not a dependency).

Hash-signature demands (plan/demands/hash-signatures-mathematics-demands.md):
- M1 `Counting.Blocks` — `blocks` Σᵢ Fin bᵢ ≅ Fin (Σ bᵢ), `rank-value`, `total-permute`, `total-++` (fef3904).
- M2 `Combinatorics.BoundedComposition` — `layer` Layer w n s ≅ Fin (C w n s), `Table.row-correct`
  (C(4,64,133) checked in 8 s via the table; ee7d3d4), `Complement.symmetric` (8077dc9).
  `Combinatorics.MixedComposition` — unequal radices `layer`, unions of layers `union` (73480d6).
  `Combinatorics.CompositionGenerating.layers`, `power` (C = [z^s](1+…+z^{w−1})ⁿ; cfbb7c0).
  Open: derive BoundedComposition from MixedComposition (DRY).
- M3 `Algebra.OptimizationCertificate` — `deficit`, `deficit-square`, `tangent`, `Threshold.threshold`;
  `Algebra.RationalSquareReflect.reflect` (bc1b026). Open: grouping equal costs.

- M4 `NumberTheory.BalancedResidue` — `fibre` (#{x<qm+r : x mod m = j} = q+[j<r]), `Laws.mass`,
  `deviation` (Σ|m c_j − N| = 2rt), `collision` (mΣc² = N² + rt), `event` (f01deab).
  Open: conditional accepted law; residue-then-fibre lift.
- M5 `Combinatorics.SymmetricChain` — `hook`, `chains` (Fin t × Fin w ≅ ⊔_j Fin (len j)), `chain-rank`
  (rank = j + u), `chain-length` (6799e5b); `chain-monotone`, `antichain-bound` (k ≤ min(t,w); 42b142f).
  `Combinatorics.SymmetricChainProduct v` — `scd n` (symmetric chain decomposition of (Fin (v+1))ⁿ with
  `rank-ok`, `symmetric`, `nonempty`, `monotone`; 01e69e0), `unimodal` (C(w,n,s) ≤ C(w,n,s+1) for 2s < nv),
  `Antichains.at-most-chains`, `Middle.chains-≤-middle`, `Middle.maximum` (antichains ≤ C(w,n,⌊nv/2⌋)),
  `layer-antichain` (every layer is an antichain). Open: unequal radices.
- M7: covered by stdlib — `Data.Vec.Properties.++-injective`, `take++drop≡id`, `Data.Fin.Properties.fromℕ<-cong`
  (irrelevant bound proofs), `Data.Nat.Properties.≤-irrelevant`; `Counting.Finite.vectors` for product codecs.

- M6 `Combinatorics.IndependentDraws.Draws` — `total-mass`, `failure` (q^K), `first-hit` ([acc x]·P x·G_K),
  `G-one` (ef2be5c); `Combinatorics.FibreReindexing.reindex` (737d663). Conditional TV: `Rational.MixtureDistance` (e91c567).
- Chain 2 closed: `NumberTheory.LinearRoots.roots-count` (#{x<N : N∣dx} = gcd(d,N)),
  `Integer.ModularKernel.roots-gcd` (42adc30).

- M8 `Combinatorics.BoundedCompositionParameters` — all six (set, field) requirement checks of ePrint 2025/1332
  decided by evaluation (80 s); `BoundedComposition.Prefix.prefix-correct`. Game-hop telescoping already in agda-probability `Games.hops`, `Simulation.compose-mixed`.

Tip: `f3767bc` (base of the quest: `6c06d40`).

Item 26: `Algebra.FrobeniusPerturbation.perturb` (bound M ≥ √‖G‖² as input; RationalSquareReflect).
Skipped: item 22 (larger, deferred).
Agda 2.10.0 is not installed (only 2.9.0); all checks use 2.9.0.
Remaining: 17 (weighted reduction, Hermite jets), 20 (Hadamard), 22, 23 (general groups), 26, 27;
subspace counting over 𝔽_q (needs reduced echelon uniqueness); item 16 rest (W² ∈ {0, 2ⁿ|K|} needs sums over
the radical K as a subgroup).

HQC_DFR demands (plan/demands/HQC_DFR-mathematics-demands.md), generic parts for agda-math; HQC-specific
bridges (restricted conditioning, decoder proxies, Model 2) stay in the HQC workstream:
- Gram products (`posSemidef_prod_mul`), stabilizer sums (`norm_sq_sum_tmul_eq_card_mul_sum`).
- Multivariate majorant with signed moment intervals (reuse `Certificate.IntervalSum`).
- Nested events: ∏(1+(A+B)x+Bx²) = (1+x)^(u+v); mixed factorial moments.
- Directed rounding of truncated convolution; normalization from adjacent ratios.
- Composite cyclic shift partition Fin d × Fin m ≅ ℤ/n.
- Binomial-ratio maximum lemma for R_f (restricted support); orbit discrepancy core (weighted variance).
- HQC done: `Algebra.GramProduct` (8ffcab3), `Algebra.StabilizerSum` (4645d64), `Certificate.MomentMajorant`
  (84dc350), `Combinatorics.NestedEvents.selections` (2496d4c), `Certificate.RatioNormalization` (b07d140).
  `NumberTheory.CyclicOrbits.orbits` (Fin d × Fin m ≅ ℤ/n, a + jh) and `Counting.FinInjective.bijection` (aaae07e).
  Open: transfer-matrix enumerator for composite n; floor rounding step and multiplication trees;
  first-selected recurrence. `Algebra.OrbitVariance.variance`, `orbit-discrepancy` (d938045);
  `Combinatorics.WeightedBlocks.convolution` (tuple sums = [z^e] ∏ profiles; 0925ecd). `Certificate.TruncatedConvolution` lives at `Algebra.TruncatedConvolution`
  (`prefix-conv`, `difference`, `error-bound`; e472577); `RatioNormalization.Mode.mode` (d159840).

SmallWood demands (plan/demands/SmallWood-mathematics-demands.md), generic parts:
- P0.1 split kernel V ≅ ker L × W; P0.2 affine fibres + conditional images; P0.3 joint affine views;
  P0.4 common-part coupling; P0.5 residual uniform sets; P1.6 basis extension, towers; P1.7 rank
  recurrence A_{j+1}(r) = q^r A_j(r) + (q^d − q^{r−1}) A_j(r−1); P1.8 ratio sets.
- SmallWood done: `Algebra.SplitKernel` (`split`, `Sums.projection-sum`; 7159041), `Combinatorics.RankGrowth`
  (`A`, `normalization`, `closed` A_j(r) = [j,r]_q·∏(q^d − q^i); dd6e506 + latest), `Rational.CommonPartCoupling` (`distance`,
  `Coupling.left-marginal`, `right-marginal`, `mismatch`; f6ebc63). `Diagonal.equal` (d = 0 ⇒ p = q; a72c39c); `Rational.MixtureDistance.mixture`, `bound` (e91c567);
  `Counting.ResidualUniform.posterior-bound` (P0.5; e11e156). Open: sequential coupling extension; P1.8 field-specific part (ratio map injectivity, scaled-basis
  independence); P1.6 towers/packing. P1.8 counting core: `Counting.FreeOrbits.image-bound` (8714768).
- SmallWood P1.6 core (a3f9820): `LinearAlgebra.BasisExtension` — `in-span?`, `extend`, `complete`, `basis` (independent
  spanning family containing v₀).
- SmallWood P0.2: `LinearAlgebra.AffineSolve` — `last-column`, `decide` (solution or refutation of Ax = b),
  `Fibre.to/from/from-to/to-from` (solutions = x₀ + N_A u; 38a3a6a). Open: conditional images B(ker A).
- SmallWood P0.3: `LinearAlgebra.AffineView.same-law` (0ac239f), `fibre-size` (5efd7fc), `converse` (equal laws ⇒
  offset difference ∈ im B; f3767bc). P0.5 done (`Counting.ResidualUniform`).

Session ended at usage limit (clock ~14:13). Open next: HQC composite transfer enumerator, SmallWood P0.4 sequential
coupling, P1.8 field part, M5 unequal radices, DRY BoundedComposition ← MixedComposition.

## Session 9 (2026-12-10, P0 polynomial chain)

Coefficient-level polynomials over a commutative ring with ≡ (lists, `_≈ₚ_` = all coefficients equal):
- `Algebra.Polynomial.Base` — ring laws, `eval` homomorphism, `polyRing` (stdlib CommutativeRing; use
  `Ring.IntegerSolver polyRing` for polynomial identities) (d415126, 22673ec).
- `Algebra.Polynomial.Degree` — `Degree`, `view`, `degree-unique`, `_≈?_`; `Domain.degree-*`, `zero-product`, `cancel`.
- `Algebra.Polynomial.Roots` — `factor` (synthetic division), `root-factor`, `Domain.strip`, `product-divides`,
  `multiplicity-bound` (Σ mᵢ ≤ deg f; Mathlib `Polynomial.card_roots'`), `roots-bound`, `zero-of-roots` (a8145f8).
- `Algebra.Polynomial.Euclid` — `monic-division` (bridge to agda-polynomial-algebra `Polynomial.Monic`), `divide`,
  `gcd` with Bézout, `greatest` (8dd94b8). Examples over 𝔽₇ (`RootsExample`, `EuclidExample`).
Next: Euclid's lemma / coprime factors, polynomial CRT, irreducibility, Frobenius/minimal polynomials.
- `Algebra.Polynomial.Congruence` — `_≈[_]_`, `quotient f` (A[X]/(f) as CommutativeRing), `Coprime`, `inverse-mod`,
  `crt`, `crt-unique` (e2d1d8f). `Algebra.Polynomial.FieldQuotient` — `divides?`, `coprime`, `Irreducible`,
  `field-inverse`, `small-irreducible` (deg 2–3 without roots); example 𝔽₄₉ = 𝔽₇[X]/(X²+1) (82ef9c4).
- SmallWood P0.4 sequential extension: `Rational.SequentialCoupling` — `J`, `left-marginal`, `right-marginal`,
  `mismatch` (exact), `mismatch-bound` (a97dfd2). Iterating over t steps needs flattening Fin n × Fin m (open).
- HQC rounding: `Algebra.RoundedConvolution` — `Rounding`, `Tree`, `lower`, `error`, `bound-closed` (adf996e).
  Open: a concrete floor rounding at scale S over ℚ (loss ≤ s/S); first-selected-index recurrence; composite
  transfer enumerator (plan: Vec Bool n ↔ Vec (Vec Bool m) d via `CyclicOrbits.orbits`, weighted sum bijection).

Agent-security demands (plan/demands/agent-security-mathematics-demands.md), added 2026-12-10:
- A1 covered by stdlib `Data.Fin.Subset` / `Data.Fin.Subset.Properties` (`⊆-antisym`, `p∩q⊆p`, `x∈p∩q⁺`, lattice
  structures); no port needed. A6 sequential bound: `Rational.SequentialCoupling` + agda-probability `coupling-bound`.
  Open: A2 dependency composition, A3 reachability/Warshall, A4 budget conservation, A5, A7, A8.
- A4 `Algebra.ResourceAccounting` — `OrderedMonoid`, `Step` (spend/delegate), `conservation`, `invariant`,
  `ℕ-ordered`, `product` (377afff). A3 `Graph.Reachability` — `shortcut`, `simple-length`, `within?`,
  `reachable?`, `preserve` (eded27d). A2 `Dependency.Composition` — `Depends`, `⋃[_]_`, `compose`,
  `conditional`, `_⊙_`, `⊙-assoc`, identities (40e5c39). Open: A3 Warshall recurrence, A5, A7, A8.
- P0.2 `Algebra.Frobenius` — `absorption`, `prime-divides`, `Characteristic.frobenius-+`, `frobenius-*`;
  example: Frobenius on 𝔽₄₉ maps X ↦ −X (bf11328). Blocker: minimal polynomials over setoid coefficients.
- P0.2 `Algebra.Polynomial.Irreducibility` — `irreducible?` (monic trial division over finite fields, complete via
  `Euclid.Normal`), `irreducible-count`; 𝔽₂ counts I(1..5) = 2,1,2,3,6 by evaluation (1b0d93a). Gauss's formula not proved.
- P0.3 composite enumerator done: `Counting.WeightedFinite` (c7be7b7), `Matrix.CompositeCycle.enumerator`
  Σ_x ∏ T(xᵢ,x_{i+h}) = (Σ_z cyc z)^gcd(n,h) (82c244e), `Matrix.CycleWeight.cycle-trace` (5d21275),
  `enumerator-trace` = (tr T^m)^d (ab1a69e).
- P0.3 first-selected recurrence: `Combinatorics.FirstSelected.recurrence` (D t f = Σ admissible patterns; 277e818).
- P0.5 M5 unequal radices: `Combinatorics.SymmetricChainMixed` — `scd vs`, `at-most-chains` (fc86510 moved
  `flatten` to `Counting.Blocks`). Open: middle-layer maximum and unimodality for mixed radices (needs chains
  crossing the middle, as in `SymmetricChainProduct.Antichains.Middle`, with `MixedComposition.layer` counts).
- `Algebra.Polynomial.FieldQuotient.reduce`, `unique-representative` (basis 1..X^(d−1); d85c72f); `lin-coprime`,
  `hermite` (Hermite interpolation, residue form; 904301e). `Congruence.coprime-*`, `coprime-pow`, `crt-many` (1ad958d).
- `Algebra.Frobenius.frobenius-eval`, `frobenius-root` (c835d8f), `fermat` ((n·1)^p = n·1; e51955c).
- A8 `Graph.Invariant` — `invariant?`, `sound`, `complete`, `safe?`, `reachable-least` (6711bed);
  `Order.LeastFixedPoint` — `iter`, `stabilize` (≤ n steps), `lfp`, `fixed`, `least` (55ed333).
- A5 `Dependency.Composition.⊙-mono`, `⊙-distribˡ-∪`, `⊙-distribʳ-∪` (ff537f8); `ResourceAccounting.total-mono` (5a8cbcf).
- A7 `Encoding.Codec` — `symbol`, `_⊗_`, `Tagged._⊕_`, `Lists.list`, laws `roundtrip`/`canonical`, `encode-injective`
  (6535193); `Graph.Trace` — `valid?`, `glue`, `split`, `reach` (5c43688). Open: A3 Warshall; A6 TV composition
  with sup over kernels (have coupling version); finite-map update/lookup laws (stdlib `Data.Vec` updateAt laws exist).
- P1.7 `Fourier.PairingInversion.inversion` (G(F f)(y) = m·f(−y) for orthogonal character pairings; grh
  `Exchange.matrixFourier_matrixFourier`, generalized; NTT example; 056e2cf). `Fourier.DotProduct.dot-orthogonal`
  (grh `sum_addChar_dotProduct`; one-variable orthogonality as hypothesis).
- P1.6 `Algebra.Polynomial.Taylor` — `compose` (ring hom, `compose-assoc`, `compose-X`), `taylor`, `expand`,
  `jet⇒divides`, `divides⇒jet` ((X − a)^m ∣ f ⟺ first m Taylor coefficients vanish; 35766f1).
  Open: weighted multiplicity Nullstellensatz (multivariate), Hensel lifting.
- P0.2 towers: `Algebra.Polynomial.CanonicalQuotient` — `norm`, `norm-unique`, `isCommutativeRing` (≡ on Vec F d),
  `_≟ₖ_`, `Field.inverseₖ`; example 𝔽₂ ⊂ 𝔽₄ ⊂ 𝔽₁₆ with 6 irreducible quadratics over 𝔽₄. This removes the
  setoid-coefficient blocker for polynomials over F[X]/(f) (minimal polynomials of Frobenius orbits now possible).
- P0.2 minimal polynomials: `Algebra.Polynomial.Conjugates` — `mapP` ring hom, `orbit-poly`, `fixed-poly`,
  `fixed-coefficients`, `root`; example: Frobenius orbit {X, X²} in 𝔽₄ gives Y² + Y + 1. Open: fixed elements of
  Frobenius = prime field (use `roots-bound` on Y^p − Y with Fermat's p roots); minimality/irreducibility of the
  orbit polynomial; Gauss's counting formula.
- `Algebra.PrimeField.fixed⇒prime` (x^p = x ⇒ x = n·1, n < p; via `roots-bound` on Y^p − Y and `fermat`), with
  `distinct` (0·1..(p−1)·1 distinct) as hypothesis; 𝔽₇ example. Together with `Conjugates.fixed-coefficients`:
  orbit polynomials of Frobenius have prime-field coefficients.
- SmallWood P1.7 punctured variant: `Combinatorics.GrowthRecurrence` — generic `G`, `step`, `normalization`;
  `Punctured.punctured-normalization` ((q^d − 1)^j) (ce867d7). Open DRY: derive `RankGrowth.normalization` from it.
- Agent-security A3: the finite recurrence requirement is met by `Graph.Reachability.within?` (bounded walks) and
  `Order.LeastFixedPoint`; Warshall: `Graph.Warshall.sound`, `complete`, `closure-*`. A6: covered by agda-probability
  `SD-bind-bind`, `data-processing`, `coupling-bound` plus `Rational.SequentialCoupling`.
- HQC rounding open: concrete floor rounding over ℚ (stdlib has `floor` but no lemmas).
- P0.4 iteration: `Rational.SequentialCoupling.flat`, `flat-mismatch` (glued coupling as a `Coupling` on Fin (n·m);
  7a82dd6). t-step bound = repeated application; not packaged as a separate theorem.

Planned next (not started):
- Cayley–Hamilton (P1.8): χ_A = det over `polyRing` of XI − A (Matrix.Determinant works over any CommutativeRing).
  Cofactors C_kj = det(A with row k := e_j); row-linearity gives Σ_j A_ij C_kj = det(A with row k := row i),
  which is det A (i = k) or 0 (repeated rows; general alternation from `D-alternating` + `Sign.sort-alternating`).
  Then A·adj A = det A·I over R[X]; compare X-coefficients of (XI − A)·Σ B_k X^k = χ·I and telescope.
- Primitive completion (P1.9): Smith form of a column with a Bézout certificate is e₁ up to a unit; the first
  column of U⁻¹·diag(±1, 1, …) is v.
- Gauss's formula q^n = Σ_{d∣n} d·I_q(d): needs unique factorization in F[X] (Euclid's lemma from Bézout is
  available via `Congruence.Coprime`) or root counting of X^{q^n} − X in towers.
- P1.8 Cayley–Hamilton done: `Matrix.Adjugate` (`row-linear`, `repeated-rows`, `adjugate-diagonal/off`; 119ca5a),
  `Matrix.Evaluation` (`ev` ring hom, `atA` = R[A]), `Matrix.CayleyHamilton.cayley-hamilton` (χ = det(XI − Aᵀ),
  χ(A) = 0 over any commutative ring; determinant trick in R[A]). Example ℤ 2×2. Each check ~3 s, ~0.6 GB.
- `Matrix.CayleyHamilton.coprime-inverse` (1 = s·p + t·χ ⇒ s(A)p(A) = I; 40d7447).
- P1.9 `Integer.PrimitiveCompletion.complete` (Bézout-certified primitive vector = first column of an invertible
  integer matrix, via `Integer.Hermite`).
- P1.10 `Matrix.Projection` — `adjoint`, `Idempotent.orthogonal`, `pythagoras`, `Contraction.contraction`
  (‖Pu‖² ≤ ‖u‖² for symmetric idempotent P over ordered rings; ℚ example).

### Session 9 summary (base faef7d4, tip see `git log -1`)
Branch `tmp`, Agda 2.9.0, stdlib 2.4, agda-polynomial-algebra fe8875a, agda-probability 5342b92 (unchanged pins).
All modules `--safe --without-K`; every module and example checked before commit (typical 1–3 s, ≤ 0.9 GB).
P0 status: 1 done (coefficient polynomials, division, gcd/Bézout, multiplicity bound, Euclid's lemma);
2 mostly done (quotient fields, canonical towers, Frobenius, conjugates, prime field, irreducibility counts;
open: Gauss's formula); 3 done (composite enumerator + trace form, first-selected recurrence, rounding trees;
open: concrete floor rounding over ℚ); 4 done (sequential coupling + flattening); 5 done (unequal radices).
P1: 6 Hermite/Taylor jets done (multivariate Nullstellensatz open); 7 pairing inversion + dot-product
orthogonality; 8 Cayley–Hamilton + coprime inverse; 9 primitive completion (Smith/Hermite algorithms existed);
10 projection contraction. Agent-security A1–A8 covered (A3 via bounded walks; Warshall in `Graph.Warshall`).
Slowness notes: SLOWNESS.md; OOM incident: OOM-REPORT.md (resolved in 64d0f81).
- A3 Warshall: `Graph.Warshall` — `sound`, `complete`, `closure-sound`, `closure-complete` (cut at first and last visit).
- `Rational.Floor` — `int`, `floor-div`, `floor-≤`, `floor->` (e1ef1f2). Next for the HQC floor rounding instance
  (`Algebra.RoundedConvolution.Rounding` over ℚ): needs int(z+1) = int z + 1 in ℚ (normalization; try
  `Data.Rational.Properties` toℚᵘ homomorphisms) and scaling by 1/S.

## New P0 tasks (2026-12-10, after c8877f4)
1. Efficient bounded-composition rank/unrank (tables; equivalence; unequal radices; unions; extraction timing).
2. Conditional acceptance and adaptive sampling (balanced modulo conditional law, truncated retries, history-
   dependent acceptance, posterior uniformity / likelihood-weighted posterior).
3. Conditional affine distributions (SmallWood P0.2–P0.3).
4. Field-tower coordinates and packing (SmallWood P1.6).
5. Ratio-set bounds (SmallWood P1.8).
- Task 1 done: `Combinatorics.CompositionRank` — `rows`, `count-correct`, `rankℕ`, `unrankℕ`, `rank-equiv`,
  `unrank-equiv`, `unrank-rankℕ`, `rank-unrankℕ`, unions (`union-rankℕ`, `union-rank-equiv`, `union-unrankℕ`,
  `union-round-trip`) (56d0012; `MixedComposition.guard` made public). Compiled timing: BENCH-COMPOSITION-RANK.md.
- Task 2 done: `Combinatorics.AdaptiveDraws` — `fail`, `law`, `used`, `conservation`, `Bounds.fail-bound` (≤ β^K),
  `Bounds.used-bound` (≤ Σ β^j), `Independent.used-exact` (expected draws = Σ_{j<K} q^j), `Independent.law-exact`
  (first accepted output P(y)·[acc y]·G′_K) (2123b84, fdf7e6d); `NumberTheory.BalancedResidue.accepted` (uniform
  accepted residues; 3ed6cc6); `Combinatorics.LikelihoodPosterior` — `joint-factor`, `uniform-on` (b0c4e8f).
  Deterministic posterior uniformity = agda-probability `uniform-given-count`; Bayes = `bayes`/`given-mul`.
- Task 3 done: `Counting.Parametrized.parametrized` (1f41fa2); `LinearAlgebra.EncodeLinear` (`encode-+`, `encode-*`,
  `matrix`, `encode-matrix`, `dot-dot`; 2b340d8, 073cc50); `Elimination.project-cong` made public (30335c1);
  `LinearAlgebra.ConditionalAffine` (`sample`, `conditional`, `reachable`; 5aa54bc); `LinearAlgebra.ImageInclusion`
  (`included?` decides A(ker C) ⊆ im B via kernel-basis columns, `Simulator.simulate`; e3d1ace);
  `LinearAlgebra.ConditionalFibre.fibre` (q^nullity(B·N) preimages per reachable point). Open: the concrete split-mask
  HVZK view (SmallWood P0.3 application) is not attempted.
- Task 4 done (partial): `Algebra.Tower` (`Basis`, `hom-sum`, `Product.expand`/`unique`: product basis e_i f_j; ef092fc),
  `Algebra.TowerPacking` (`mle-sum`, `mle-hom`, `pack-mle`, `Over.pack-mle-over`; 1fd0da7). Bases containing 1:
  existing `LinearAlgebra.BasisExtension.basis` (given vectors kept, as last ones). Open: cardinality |K| = q^(ab)
  as a Counting.Finite statement; flattening Fin a × Fin b to Fin (a·b).
- Task 5 done (partial): `Algebra.RatioSet` (`ρ`, `ρ-injective`, `meet⇔ratio` [needs only 1−r ≠ 0], `Scaled.scaled-independent`;
  68aa6d6) and `Counting.RatioSet.ratio-bound` (k·|R| ≤ A·B via FreeOrbits; example over 𝔽₃). Open: the probability
  bound #{r : r∈{0,1} or Meets r} ≤ 2 + |R| (needs a subset-injection count lemma; `FreeOrbits.injection-bound` is private).
- Slowness noted this round: ImageInclusionExample `with` on decision procedure (32 s/5.3 GB → 1.6 s), see SLOWNESS.md.

## PFR demands (plan/demands/PFR-mathematics-demands.md), started 2026-12-10
- Task 5 finished: `Counting.SubsetInjection.subset-injection` (fb63344); `Counting.RatioSet.Bad.bad-bound` (5a01cb2):
  values r with 1−r≠0 and a nonzero meet number ≤ |R|; plus 2 for r∈{0,1} (stated in the doc, not as a theorem).
- Support: `Algebra.LagrangeIdentity.weighted-lagrange`, `Algebra.OrderedSums.weighted-cauchy-schwarz` (3c776ea; lemma body
  in 4c72b29 — 3c776ea only added its doc line by mistake), `Algebra.RationalOrder.cancel` (d656d86).
- P0.3 chi-square: `Algebra.ChiSquare` (dff3858) — density form p = q·t (support inclusion without division);
  `D₂-nonneg`, `D₂-moment`, `transfer`, `variance-moment`, `event`, `signed` ((2TV)² ≤ D₂), `uniform`.
  `Algebra.ChiSquareKernel.contraction` (0fdbc0a): data processing under stochastic kernels.
- P0.2 collision: `Algebra.Collision` (e42f46c) — `collision-≤-max`, `point-≤-collision`, `event-collision`,
  `Guess.guess-optimal`, `row-collision`, `guess-squared`, `Best.best`/`best-optimal` (argmax guess, total order).
  LeanSig example (3/5, 2/5): collision 13/25. Open: conditioning-on-event bounds M(p|E) ≤ M/a (trivial, not stated);
  |A∩(B+z)| formula for U_A − U_B: done, `Counting.DifferenceCount` (+ zero, swap). DONE `Counting.DifferenceEnergy.difference-energy` (d = r_{A,−B}, corr_{−B} = corr_B; also `differences-reflect`, `corr-reflect`).
- P0.1: `Rational.ConditionalCopies` (b4f9170) — `copies`, `marginalˡ`, `marginalʳ`, `independent`, `zero-row`.
  Open: k copies; factorization for separate independent pairs; equality-conditioning counterexample.
- P0.5: `Algebra.ConvolutionCollision` (f21ff99) — `collision-gap` (exact), `collision-decreases`, `max-decreases`.
  `invariant⇒equal`, `equal⇒invariant` (zero gap ⇔ support-invariance, antisymmetric order). Open: explicit stabilizer subgroup, subgroup averaging projection.
- P0.4: `Algebra.QuotientConvolution.push-conv` done (see git log). Open: P0.4 (fibre regrouping done: `push-total`, linearity `push-+`, `push-*`, `push-point`; pushforward of convolution under a
  homomorphism), P1.6 symbolic log calculus, P1.7, P1.8 (Ruzsa covering).

## Reuse audit after the AGENTS.md "Reuse before porting" rule (2026-12-10)
Overlaps found in this session's work (to be replaced by imports; no new definitions added after the rule):
- Point/delta sums: `QuotientConvolution.point`, `ImageInclusion.dot-unit`, `Counting.Parametrized.point-sum`,
  `FreeOrbits.point` duplicate agda-probability `Matrix.Base.delta-left` (stated with the identity matrix `I`,
  not `does (i ≟ j)`; a one-line bridge `I i j ≈ [ does (i ≟ j) ]` is needed) and agda-finite-fourier
  `Algebra.FiniteSums.select`.
- Convolution: `QuotientConvolution.conv`, `ConvolutionCollision.conv` vs agda-finite-fourier
  `Fourier.Convolution.convolution` (pushforward form, level 0 only; agda-math does not yet depend on
  agda-finite-fourier — adding it is acyclic if agda-finite-fourier does not depend on agda-math).
- Local `sum-nonneg`, `mul-nonneg`, `Σ-scale` helpers repeated in ChiSquare, ChiSquareKernel, Collision,
  ConvolutionCollision, AdaptiveDraws: candidates for one shared ordered-sum lemma (agda-probability
  `Probability.Order.Properties` already has `sum-mono`; check for nonnegativity there first).
- Cauchy–Schwarz: agda-probability `Probability.CauchySchwarz` (list form) vs agda-math `Algebra.OrderedSums`
  (Fin-indexed ordered rings) — different statements; keep, cross-reference.
- Done: agda-finite-fourier added as a dependency (211ea89), pinned at 65ec2422f38a5fed4e8f49d685c768eaa0bfc403
  (on origin/develop; it depends on agda-number-theory 616ead012972ed27242499f94e4b3d4df5d1bda8, also on
  origin/develop). No module-name clashes with agda-math. Local zero-sum helpers replaced by stdlib
  `sum-replicate-zero` (bf28baa).
- Deferred to migration: point sums (fourier `select`/`delta` is level-0 only, our modules are level-polymorphic;
  agda-probability `Matrix.Base.delta-left` needs a bridge `I i j ≈ [does (i ≟ j)]`), the two `conv` definitions,
  and shared nonnegativity helpers. Cauchy–Schwarz formulations kept as distinct statements.

## HQC backlog round (plan/demands/HQC_DFR-mathematics-demands.md, seed-free report), 2026-12-10
Existing coverage found (not redone): agda-probability `SeedMoment` (Lemma 3.7), `CoreDeletion` (Lemma 3.8),
`SliceMoments` (q_m), `FactorialMoments`, `Majorant` (univariate), `JointInclusion`; agda-math
`Certificate.RatioNormalization` (adjacent-ratio normalization, P1), `Algebra.RoundedConvolution`,
`Combinatorics.FirstSelected`, `Matrix.CompositeCycle` (earlier rounds).
New this round:
- `Rational.FloorRounding.rounding` (ffba3df): ⌊x·S⌋/S is a `Rounding` with loss s/S — closes the concrete ℚ instance.
- `Combinatorics.NestedMoments.nested`, `NestedMomentsExpectation.mixed-expectation`, `nested-moment` (c15b155):
  P1 nested factorial moments, C(v,j)C(u−j,i), no independence.
- `Combinatorics.SliceCorrelation.submultiplicative` (7bf3888), `bernoulli-domination`, `ff-split`, `ff-mono` (b595063):
  slice negative correlation q_{a+b} ≤ q_a q_b and q_s ≤ (w/n)^s (monomial negative association, Joag-Dev–Proschan).
- `Combinatorics.IntersectionTransform.falling-vandermonde`, `transform` (ce981bc): seed-report §2 transform.
- `Certificate.MomentMajorant.majorant-sound`, `from-domain` (16e4e5a): P0 multivariate majorant.
- `Algebra.GramProduct.gram-product`, `schur`, `schur-nonneg` (49b764c): P1 Gram products.
- `Algebra.OrbitDiscrepancy.orbit-discrepancy`, `regroup` (38b493e): algebraic core of the P0 orbit-averaged
  discrepancy identity (the Walsh/independent-XOR step is in agda-hqc `HQC.NoiseCharacters`).
Open (HQC): cyclic additive-energy decomposition E = 2w²−w+4A+8Q and interval energy; mixed-shift forest count;
cluster-expansion bound E[C(X,j)] ≤ [z^j]exp(ΣD_s z^s) (needs component decomposition; submultiplicativity done);
P0 projection bridge (pattern-count → restricted support) and max lemma;
P0 weighted coefficient-convolution recurrence vs profile sums; P1 stabilizer-sum norm; full negative association.
- `Algebra.StabilizerSum.stabilizer-sum` (84855c8): P1 stabilizer-sum norm, ‖Σ_a e_{a·x}⊗u_a‖² = |G|·Σ_{s·x=x} κ(s).
- Already covered (no new code): P0 weighted coefficient convolution = `Combinatorics.WeightedBlocks.convolution`
  (+ `CompositionGenerating`); P0 maximum lemma = `Certificate.RatioNormalization.Mode.mode` (HQC instance R_f with
  ratio (e−f)(n−e)/((n−s−e+f+1)e) to be supplied at migration); restricted-support transfer = agda-probability
  `Probability.Counting.dominated` once per-pattern ratios are bounded.
- `Combinatorics.IntervalEnergy.interval-overlap`, `energy` (2059baf): interval overlaps m−h and 3E = 2m³+m.
- `Combinatorics.EnergyDecomposition.decomposition` (see git log): E + w = 2w² + 2M + D for commutative cancellative
  ⊕ without 2-torsion; M = ordered 3-APs by middle (= 2A), D = pairwise-distinct solutions (= 8Q). Open: the
  identities M = 2A, D = 8Q as counts of unordered sets (quotient by symmetries).
- Remaining open generic HQC items: linking interval energy to ℤ/n quadruple counts, Catalan forest count for mixed shifts,
  cluster-expansion bound (component decomposition), full negative association (increasing functions).
- Energy symmetry (758a271): `EnergyDecomposition.progressions` (M = 2A), `quadruples` (D = 8Q), `four-eight`
  (E + w = 2w² + 4A + 8Q). Hypotheses: commutative, cancellative, no 2-torsion (all odd cyclic groups).
  A, Q are canonical ordered counts (x < y; a < b, c < d, a < c).
- Cluster expansion (51b068e): `Algebra.ClusterRecurrence.comparison`, `comparison-upto`: from the rooted inequality
  j·S_j ≤ Σ_s s·D_s·S_{j−s} and a supersolution c (e.g. exp coefficients), S_j ≤ c_j; bounded form is a checkable
  certificate. Open: deriving `Rooted` for a concrete hypergraph (component of a marked edge via reachability —
  `Graph.Warshall` exists; union-size additivity; weighted injection (F, e) ↦ (C, e, F∖C); slice
  submultiplicativity is done) and the cycle specialization D_s = n·q_{s+1}.
- Cluster expansion completed (f10fc02, 52bbd94, 28ed6ed, 82c5807, b665541):
  `Combinatorics.SubsetSums` (sums over Boolean vectors, `point`, `decompose`: injection by point masses);
  `Combinatorics.Components` (component of a marked edge via `Graph.Reachability`; `rebuild`, `root`,
  `connected`, `separated`, `size-split`, `usize-split`, `size-root`);
  `Combinatorics.ClusterRooted.rooted`: j·S_j ≤ Σ_{s=1}^{j} s·D_s·S_{j−s} for any nonnegative submultiplicative
  q (slice: `SliceCorrelation.submultiplicative`; independent inclusion: q(k) = p^k), and `Bound.moments`:
  S_j ≤ c_j for every supersolution c (exp coefficients). Example: path hypergraph, q = 2^{-k}.
  Remaining for HQC use: instantiate q with the cross-multiplied slice inequality over ℚ (q_k = (w)_k/(n)_k as a
  rational; submultiplicativity follows from `submultiplicative`), the shift-cycle D_s = n·q_{s+1}, and coloured
  slices (product of colourwise q).
- Specializations (2f330d8, 0b29dd2, 7093b9d, cycle example):
  * `Rational.SliceWeight.q`, `q-nonneg`, `q-sub`: q_k = (w)_k/(n)_k over ℚ, submultiplicative (from ℕ
    `submultiplicative` by cancelling the positive denominator); instance in `Rational.SliceWeightExample`.
  * `Combinatorics.ClusterRooted` now takes any additive weight (wt, ⊕, wt-split); `Components.cover-split` public.
  * `Combinatorics.ColouredUnion`: `cwt` (covered vertices per colour), `cwt-split`, `Product.Q` = Π_c q_c,
    `Q-nonneg`, `Q-sub` (componentwise ⊕); uses `Probability.Colours.same`. Example with two colour slices.
  * Cycle: `CycleClustersExample` verifies D_s = n·q(s+1) (s < n) and D_n = q(n) on the 4-cycle by computation.
    OPEN: the general theorem. Plan: for connected C with |C| = s < n pick g ∉ C (Fin search), cut the cycle at g
    to a path, show the cut coordinate of edges in C changes by ±1 along adjacency inside C (discrete
    intermediate-value argument on `Star` paths), so C is the arc starting at its first edge after g; arcs of
    length s < n cover s + 1 vertices; C ↦ start is injective (≤ bound suffices for the cluster bound; equality
    needs arcs connected). D_n: only the full set has n edges.

## Negative association: what it would add (assessment, no code)
Already proved: slice monomial negative correlation q_{a+b} ≤ q_a q_b and Bernoulli domination q_s ≤ (w/n)^s
(`SliceCorrelation`). These give binomial-moment domination E[C(|X∩T|, s)] ≤ C(|T|, s)(w/n)^s, hence
exponential-moment (Chernoff) upper tails of linear counts |X ∩ T| — the main use of NA for a single slice — and
the cluster bound. Full NA (Joag-Dev–Proschan) adds: E[f(X_S)g(X_T)] ≤ E f · E g for increasing f, g on disjoint
blocks, i.e. Pr[⋂ A_i] ≤ Π Pr[A_i] for increasing events on disjoint blocks of ONE slice. HQC relevance is limited:
(1) RM/decoder failure events are not monotone in the error support; only monotone proxies (block hit counts above
thresholds) qualify; (2) the HQC noise X*R ⊕ Y*S ⊕ E is not a slice and XOR destroys monotonicity, so NA applies
at most to the final fixed-weight term E. Recommendation: do not formalize full NA now; if needed, formalize the
Chernoff corollary from Bernoulli domination (cheap) and the disjoint-block product bound for monotone proxies.

## Migration list for HQC (agda-math → agda-hqc consumers / foundational libraries)
Generic, reviewed candidates (keep in agda-math until review; migrate to agda-probability where noted):
- Rounding/convolution: `Rational.FloorRounding`, `Algebra.RoundedConvolution`, `Algebra.TruncatedConvolution`,
  `Certificate.RatioNormalization`, `Certificate.IntervalSum`, `Certificate.MomentMajorant`.
- Slice/fixed weight (→ agda-probability): `Combinatorics.SliceCorrelation`, `Rational.SliceWeight`,
  `Combinatorics.IntersectionTransform`.
- Moments: `Combinatorics.NestedMoments(+Expectation)`, `Algebra.Collision`, `Algebra.ChiSquare(+Kernel)`,
  `Rational.ConditionalCopies`.
- Cluster expansion: `Combinatorics.SubsetSums`, `Combinatorics.Components`, `Combinatorics.ClusterRooted`,
  `Combinatorics.ColouredUnion`, `Algebra.ClusterRecurrence`.
- Additive structure: `Combinatorics.EnergyDecomposition`, `Combinatorics.IntervalEnergy`,
  `Algebra.OrbitDiscrepancy`, `Algebra.GramProduct`, `Algebra.StabilizerSum`, `Algebra.ConvolutionCollision`,
  `Algebra.QuotientConvolution`.
Open before migration: general cycle cluster weights; mixed-shift forest count; linking interval energy to ℤ/n
quadruple counts.

## Status 2026-12-11 (after HQC hypergraph-counting note, ~/Downloads/HQC-hypergraph-counting-and-negative-association.md)
- Done & committed: rational slice weight (2f330d8), additive-weight ClusterRooted + public cover lemmas (0b29dd2),
  coloured classes (7093b9d), 4-cycle cluster check (642569b), cycle-arcs base chunk (ab10878).
- IN PROGRESS, uncommitted in src/Combinatorics/CycleArcs.agda: checked (each section passed before the last one
  was appended): cut coordinates, meets-step, c-adjacent, `Inside.ivt` (intermediate values along paths),
  `argmin`/`argmax`, `arc`, `add-injective`, `arc-size`. The final section `connected-arc` exhausts 5 GB
  (>250 s); suspected cause: unification against unfolded `conn`/`reach` (reachability search). Tried: replacing
  `rewrite` by a Boolean lemma; explicit `all-elim` predicates — still exhausts. Resolved by the user in c2553f9 (generic connectivity witnesses first).
  into a separate module taking `reach`-facts as abstract hypotheses (path between members), or make
  `Within.reach` abstract (`abstract`/opaque) so the type checker cannot unfold `reachable?`.
- Not started: arc cover |⋃ arc| = s + 1, `cycle-clusters` (D_s ≤ n·q(s+1), D_n ≤ q(n)), interval-energy bridge to
  ℤ/n quadruples, plane-forest recurrence T(c,t) + encoding injection, hitting-set rational tail (check
  agda-probability first). Migration pending these.

## Status 2026-12-11 (continued after user fix 8321d7c)
- Cycle: `CycleArcs.connected-arc` (user fix: `connected-arc-core` + abstract `path-from-conn`), `cover-arc`,
  `arc-cover` (4447cc3); `Combinatorics.CycleClusters.D-arc` (D_s ≤ n·q(s+1), 1 ≤ s < n), `D-full` (D_n ≤ q(n))
  (5711ae9). Equality direction not formalized (not needed for the cluster bound); n = n₂ + 3.
  Shift graphs of prime n: relabelling to the standard cycle is stated in the doc, not formalized.
- Hitting-set tail (b3586e9): `Algebra.HittingSet.product-bound` E[Π(1+bXᵢ)] ≤ C·Π(1+bpᵢ), `tail-bound`
  Pr[X≥T]·(1+b)^T ≤ C·Π(1+bpᵢ). Nothing equivalent existed in agda-probability.
- Interval energy bridge (f2bb329, 877df9c): `IntervalQuadruples.pairs`, `distance-energy`, `quadruples`,
  `energy-closed` (3·#{a+b=c+d} = 2w³+w); `IntervalEnergyCyclic.cyclic-interval`, `cyclic-closed` for ℤ/n with
  2(w−1) < n. Example ℤ/7, w = 4: E = 44.
- Lesson confirmed: `with` on `conn C` (reachability) exhausts memory; pattern-match on Boolean variables
  (`cases C (conn C) … refl`) instead.
- REMAINING before migration: plane-forest counting (C_s, T(c,t) recurrences; encoding injection
  (forest, component order) → (shape, roots, labels); union bound with q_{t+c}). Not started.
- Forest counting (f24decf, ac03851): `Combinatorics.PlaneForests` — binary-tree shapes (first child / next
  sibling), `trees`, `C` (Catalan, fuel-independent, `catalan-rec`), `trees-count`, `trees-complete`,
  `trees-sound`, `forests`, `T`, `forests-count`; examples C₀..C₄, T(2,3) = 4, T(3,5) = 27 (closed form agrees).
  `Rational.ForestBound.forest-bound`: exact B(t) = Σ_c n^c (2r)^t T(c,t) q_{t+c}/c! (q from SliceWeight).
  OPEN (probability link): Pr[m ≥ L] ≤ B(⌈L/r⌉) needs (1) each single-shift induced graph acyclic for prime n
  (the only cycle is the full n-cycle, excluded by w < n), (2) m ≤ r·(v − c) per component ⇒ spanning forest
  with ≥ ⌈m/r⌉ edges, pruned to exactly t, (3) the encoding of a forest with a component order by
  (shape, roots ∈ ℤ/n, labels ∈ 2r directions), injective, giving c!·#forests ≤ n^c (2r)^t T(c,t), and
  (4) the union bound with q_{t+c} (every t-edge forest with c components has t + c vertices).
  `Combinatorics.CycleArcs` (single-shift acyclicity) and `Counting.SubsetInjection` are the reuse points.

## Session close 2026-12-11 (branch tmp, tip ac03851; clean apart from untracked notes)

Next session: work directly on HQC DFR; pull and move mathematics only as concrete proof obligations demand (see "Migration list for HQC" above). No migration was started.

Remaining obligations (exact names):
- Forest/probability link for `Rational.ForestBound.forest-bound` (Pr[m ≥ L] ≤ B(⌈L/r⌉)):
  1. single-shift induced graph is acyclic for prime n (reuse `Combinatorics.CycleArcs` add/next/add-injective);
  2. m ≤ r·(v − c) ⇒ spanning forest with t = ⌈m/r⌉ edges (reuse `Combinatorics.Components` comp/conn/usize, `Graph.Reachability`);
  3. injective encoding (shape ∈ `PlaneForests.forests c t`, roots, edge labels) ⇒ c!·#forests ≤ n^c(2r)^t·T c t (reuse `trees-complete`/`trees-sound`, `forests-count`, `Counting.SubsetInjection`);
  4. union bound with `Rational.SliceWeight.q (t+c)` (reuse `Algebra.HittingSet.product-bound`, `Combinatorics.SubsetSums.decompose`).
- Cycle cluster equality: `CycleClusters.D-arc`/`D-full` are upper bounds only; the ≥ direction (D_s = n·q(s+1)) is open.
- Prime-shift relabelling (mixed shifts reduce to shift 1) not formalized.
- Negative association: assessed only, deliberately not formalized.

Reuse opportunities for DFR consumers:
- `ClusterRooted.rooted`, `Bound.moments` (generic in weight/⊕); instances `SliceWeight.q-sub`, `ColouredUnion.Q-sub`.
- `HittingSet.tail-bound`, `IntervalEnergyCyclic.cyclic-closed`, `IntervalQuadruples.energy-closed`.
- `PlaneForests.catalan-rec`, `T`, `forests-count`; `ForestBound.forest-bound` as an exact evaluator.
Performance rule: never `with` on `conn C`/`reachable?`; split on Bool variables via a `cases` helper (see LESSONS.md).

## Constructive mathematics mining (started 2026-12-11, branch tmp)

Parked: `CycleArcs.connected-arc` (heap exhaustion, details in SLOWNESS.md; patches `cycle-arcs-*.patch` kept untracked). No further work on it.

Source notes copied from ~/Downloads into `plan/reports/abs_shtuka/` (abs-shtuka plan, cyclotomic-CRT, Frobenius–Witt, Habiro, Takeuchi notes and their Python checkers) and three reports into `plan/reports/` (uncommitted in plan).
`MATHEMATICS-MAP.md`, `REPORT-INVENTORY.md`, `hqc-lean-candidates(1).txt` copied into `plan/reports/`; `shimada-arithmetic-ks-agda-research-notes.md` and `check_arithmetic_ks_lifts.py` into `plan/reports/abs_shtuka/`.

### Prime-power CRT block step
- Source: Mahatab–Sampath, arXiv:1401.7696v3, Lemma 2.5, block matrix (1.2), Theorem 2.6.
- Result: for additive A : G → H, with crt(x, z) = (x_i − z, A(Σx_i + z)), shift(b, z) = (b_i + z, z), unshift(b, y) = (b, y − A(Σb_i)): unshift ∘ crt ∘ shift ≈ id ⊕ A((k+1)·−), and A(n·x) ≈ n·A(x). Constructive counterpart.
- Agda: `Algebra.PrimePowerBlock.Blocks.block-diagonal`, `A-times`; example `Algebra.PrimePowerBlockExample` (n = 3).
- Checked commit: 1e8a29c (Agda 2.9.0).
- Application: Smith form A_{p^e} ~ I ⊕ pA_{p^{e−1}} without generic SNF; integer CRT decoder with obstruction certificates; ML-KEM/ML-DSA transform inversion, bicycle-code rank.
- Block form, ring level: `NumberTheory.CyclotomicBlockReduction.top-reduction`/`top-divides` (Σ_{i≤k} tⁱxᵢ ≈ Σ_{i<k} tⁱ(xᵢ − x_k) + x_k·G_{k+1}(t)), checked commit bc9ddda; lower half is existing `NumberTheory.GeometricSum.homogenize-divides`. Example `NumberTheory.CyclotomicBlockReductionExample`.
- Monic remainders (commit 4b618e5): `NumberTheory.PrimePowerRemainders.Domain.phi-remainder` (w mod Σ_{i≤k}X^{ih} = blocks xᵢ − z) and `cycle-remainder` (w mod X^h − 1 = block sum), via `Monic.unique` and `coefficients` (equal evaluations ⇒ equal coefficients over a domain with decidable equality and enough distinct points, from `Roots.IntegralDomain.roots-bound`). The evaluation identities are Horner-form inductions; the cycle quotient is explicit (suffix sums), which `homogenize-divides` does not provide. Examples n = 4, 9 (`PrimePowerRemaindersExample`).
- Recursive map and diagonal (commits a5c5081, 43e5f4f, e0393fe, 1d11d02): `Algebra.VecGroup.vecGroup`; `NumberTheory.PrimePowerCRT.level` (level e+1 = `Blocks.crt (level e)` on blocks, with congruence and additivity), `diagonal-step` (shift/unshift conjugate level e+1 to id ⊕ p·level e; inverses `shift⁻¹`, `unshift⁻¹` in PrimePowerBlock). Examples agree with the monic remainders.
- Decoder (commit 6ca3022): `NumberTheory.PrimePowerCRTDecoder.decode : Dec (Σ w, crt e w ≡ y)` over ℤ; `injective`. Divisibility decided by `Data.Integer.Divisibility.Signed._∣?_`. Examples p = 2, 3, e = 2: reconstructions and obstructions (3.4 s, 0.5 GB).
- Correspondence closed over ℤ (commits 3fc1595, 82f334a, 3562955, dd79a0c): `PrimePowerRemainders.Domain.remainder-compose` (g | f with explicit cofactor ⇒ (w mod f) mod g = w mod g; `Divides`, `divides-trans` via `Polynomial.Convolution`), `phi-divides`/`cycle-divides` (X^((k+1)h) − 1 = Φ·(X^h − 1)); `NumberTheory.PrimePowerCyclotomic.crt-residues : crt e w ≡ residues e w` (residues = monic remainders of w itself modulo Φ_{p^e}, …, Φ_p, X − 1), `decode-residues` (sound and complete integer reconstruction from cyclotomic residues). Examples n = 4, 9.
- Assumption: coefficient identification is evaluation-based (domain with decidable equality and enough points). For finite rings, replace `coefficients` by a coefficient-level product identity for `Monic.compose` (not available yet).
- Remaining: (a) composite n via coprime tensor decomposition (group-algebra reindexing along ℤ/mn ≅ ℤ/m × ℤ/n; `Algebra.GroupAlgebra`); (b) modular reconstruction — design: recurse on s·crt_e(x) ≡ y (mod M) with a scalar s; substituting xᵢ = uᵢ + z gives independent congruences s·uᵢ ≡ bᵢ (kernel size gcd(s,M), `NumberTheory.LinearRoots.roots-count`) and (s·p)·crt_e(z) ≡ y′ − s·crt_e(Σu); kernel changes of u leave the right side unchanged, so no arbitrary preimage is chosen. Needs crt_e(n·x) = n·crt_e(x) (`PrimePowerBlock.A-times`) in ≡ form; (c) Ramanujan-sum scaled inverse for composite n needs Φ_l ∤ X^m − 1 coprimality over ℚ (l ∤ m), not formalized.

### Rational Bernstein certificates (commit 1611c98)
- Result: `Rational.Bernstein.certifies?` decides whether P(lo + (hi − lo)t) equals the symbolic de Casteljau form of b, coefficient by coefficient. `upper` and `lower` show that bounds on the bᵢ bound P on [lo, hi]. `Generator.coefficients` (the bernCoeffQ formula) is untrusted.
- Examples (`Rational.BernsteinExample`): r² − r on [0,1] and r² on [1,3]; a wrong certificate is rejected. Checks in 5.1 s.
- Remaining: subdivision (split [lo, hi] and recertify) for tighter bounds.

### Fourier expansion of m-fold convolutions (commit de6c74b)
- Result: `Fourier.IteratedConvolution.iterated-transform` and `iterated-fourier`, over any commutative ring with a multiplicative kernel and an orthogonal pair.
- Relation to the source: constructive counterpart of Graham rearrangement `conditional_sum_mass_fourier_eq`. The bound `conditional_sum_mass_fourier_bound` needs norms and is not ported.
- Example: ℤ/2 over ℚ.

### Ruzsa triangle inequality (commits c1add5d, plus the sum-combine export)
- Result: `Counting.RuzsaTriangle.ruzsa-triangle`, i.e. |A−C||B| ≤ |A−B||B−C|, proved by an explicit injection.
- Related formalization: Mathlib `Finset.ruzsa_triangle_inequality_sub_sub_sub`.
- Refactor: `Counting.ProductInjection.product-injection` (|P|·|Q| ≤ |R| from an injection on P × Q) is now shared by the triangle, covering and energy proofs (51e7143).
- Ruzsa covering (cebf990): `Counting.RuzsaCovering`. The greedy scan computes `representatives`; `covering` returns t, b, b′ with a + b′ = t + b; `disjoint` gives disjoint translates; `covering-size` gives |T|·|B| ≤ |A+B|. Related formalization: Mathlib `Finset.ruzsa_covering_add` (existence only).
- Energy–sumset (29d0a89): `Counting.EnergySumset`.
  - `representations-total`: Σ r = |A||B|.
  - `representations-support`: r vanishes off A + B.
  - `energy-sumset`: (|A||B|)² ≤ |A+B|·E, via `Algebra.OrderedSums.weighted-cauchy` over ℤ.
  - `energy-upper`: E ≤ |A|²|B|.
- `Counting.EnergyFourier`: `energy-mixed` (Σ_z r(z)² = `Fourier.MixedEnergy.energy` on indicators, over ℤ), `energy-correlation`. Open: coset-cover certificates; stabilizers.

### Bernstein subdivision and interval coefficients (afaf3d6, 9b1028e)
- `Rational.BernsteinTree`: a `Tree lo hi` has split points and certificate leaves; `valid?` decides it, and `sound` gives P(r) ≤ M on [lo, hi]. Helper `affine`: r = lo + (hi − lo)t with t ∈ [0, 1].
- `Rational.IntervalCoefficients`: `eval-mono` (for r ≥ 0, coefficientwise ≤ gives evaluation ≤) and `bounded-above`, which covers moment-linear bounds with interval coefficients.
- Example: r − r² ≤ 1/4 on [0, 1] needs one split; the single leaf is rejected.
- Open:
  - correctness proof of `Generator.coefficients` (needs binomial identities; the checker makes it unnecessary for soundness);
  - degree elevation: done as a generator (`Rational.BernsteinElevation`; r − r² ≤ 1/3). Not proved: the elevation identity itself (not needed for soundness);
  - tensor-product (multivariate) boxes;
  - exact SOS checking.

### Probability (PFR demands P0.4, P0.5)
- Chi-square fibre chain rule (f0d35fc): `Algebra.ChiSquareFibre.row` and `chain`. D₂(p‖q) = D₂(P‖Q) + Σ_h s_h²·Σ_x q(u_h − 1)², so each fibre has weight P_h²/Q_h. Holds over any commutative ring and needs only row normalisation. Example: 3/8 = 1/4 + 1/8.
- Subgroup projection (f5f7bdf): `Fourier.SubgroupProjection` gives `idempotent`, `self-adjoint` and `pythagoras` (C(p) − C(Āp) = Σ(p − Āp)²). Example: ℤ/4 with H = {0, 2}.
- Open (P0.5):
  - C(Āp) = Σ_c P_c²/|H| (coset masses);
  - (Āp) * U_H = Āp;
  - zero-gap classification via the translation stabilizer (decidable stabilizer, then support in one coset, then uniform on it). This is elementary but long; next candidate.

### Difficult queue (deferred)
- Graham `conditional_sum_mass_fourier_bound`:
  - needs ‖·‖ on ℂ-valued character sums and the product bound Π‖·‖ (GrahamRearrangement/BooleanSlice/Fourier.lean).
  - The identity is ported (`Fourier.IteratedConvolution`). The bound needs an absolute-value calculus over a ring with characters (e.g. ℤ[ζ_p] with an explicit norm), which is not available.
  - The dependent fixed-weight version also needs `block_character_decay` (Fact 2.5, a cosine bound).

### Session continuation (2026-12-11, after f5f7bdf)
- `Algebra.ChiSquareProduct.moment-product` and `normalised` (c76b53d): 1 + D₂ is multiplicative on product laws. Corollary of `GramProduct.gram-product`.
- `Fourier.SubgroupProjection.coset-collision` and `averaging-convolution` (c9306be): averaging is convolution with the uniform law on H.
- `Fourier.EnergyConvolution.energy-convolution` (ecb90f8): `MixedEnergy.energy f g = Σ_z (f * g)(z)²`. This links the representation counts of `Counting.EnergySumset` to mixed energy.
- `Algebra.ConvolutionCollisionEquality` (f024ab7, 7562643, 1c736d0), over ℚ:
  - `equality`: C(p*q) = C(p) gives invariance under supp q − supp q.
  - `self-uniform`: for q = p, p is uniform on its support.
  - `support-affine`: the support is closed under x + y − y′, i.e. it is a coset.
  - Not proved: the converse, and the explicit stabilizer subgroup.
- `Rational.SOS` (ff73955): `certifies?` and `nonneg` give exact SOS certificates. Example: r − r² ≤ 1/4 on all of ℚ via (r − 1/2)², a global form of the subdivision-tree example.
- Checked with an exit-status-gated script (scratchpad `check.sh`). Typical check: 4–7 s, ≤ 1 GB.
- `Algebra.PowerEquations` (e0d5a0d), in any abelian group:
  - `necessary`, `sufficient`, `solves⇔`: a·x = c ∧ b·x = d ⇔ g·x = u·c − v·d, plus two compatibility conditions that do not involve x;
  - `obstruction`: if a condition fails, the system has no solution.
  - Example: ℤ/12. Finite systems: iterate pairwise; not packaged.
- `NumberTheory.DivisorMoebius` (a00dbcc, 07b0efe):
  - ζ is a prefix sum and μ a difference on exponent vectors ℕᵏ; `moebius-zeta` and `zeta-moebius` hold over any commutative ring;
  - generalizes `Sieve.SubsetMoebius`, which remains as the squarefree case (DRY candidate: derive it by restriction);
  - `Ramanujan.ramanujan` and `ramanujan-sum` (Σ_{d|n} c_d(m) = n·[n|m]).
  - Examples: σ(12) = 28, φ(12) = 4, c₁₂(6) = −4.
  - Open: Ramanujan orthogonality A_n B_n = n I; the connection to the cyclotomic scaled inverse.
- `Probability.UniformPushforward.weight` and `constant-fibres` (3cb31ad): (f₊U)(j) = |f⁻¹(j)|/(n+1). Composition of pushforwards is already `Probability.Weights.bind-assoc`; recorded as reuse, no new proof.
- `Codes.ReedMullerDimension` (encode, sound, complete, injective, k-binomial): dim RM(r,m) = Σ_{i≤r} C(m,i) for the recursive `Codes.ReedMuller.RM`. Equivalence with the evaluation definition: `Codes.ReedMullerEvaluation.sound`/`complete` (binary, multilinear polynomials).
- `Algebra.ReductionRootBound` (`mapP`, `eval-map`, `roots-bound`): f has at most deg f roots among points with distinct images under φ : S → D (D a domain) when φ(f) ≠ 0. This gives the Galois-ring base case with unit-separated points. Example: ℤ/4 → 𝔽₂.
  - Open: multivariate Schwartz–Zippel over Galois rings; challenge-set soundness.
- Hasse Leibniz: DONE pointwise as `Algebra.Polynomial.Leibniz.leibniz` (D⁽ᵏ⁾(fg)(a) = Σ D⁽ⁱ⁾f(a)D⁽ᵏ⁻ⁱ⁾g(a), from `compose-*` + new `coeff-*` Cauchy formula; no Vandermonde needed). Open: the polynomial identity for `Polynomial.Hasse.hasse` (vector representation) — derive from the pointwise form via Taylor at the generic point if a bivariate ring is available.
- `Algebra.SchwartzZippel` (bc67b92): `univariate`, `MPoly` (inductive family of nested coefficient vectors), `evalM`, `IsZero`/`isZero?`, `grid`, `schwartz-zippel`: s·#{x ∈ Sᵏ : f(x) = 0} ≤ k·d·sᵏ over a domain with decidable equality. Example: f = xy over 𝔽₃ has 5 zeros, against the bound 18/3 = 6.
  - Open: Galois-ring version (compose with `ReductionRootBound`: replace `univariate` by the reduction bound, with the points' residues distinct); total-degree form (needs a degree on `MPoly`); probability form via `Probability.Rational.uniform`.
  - Note: `total` is restated locally because `Probability.FixedWeight.total` is fixed to `Set`; generalising it upstream would remove that duplication.
- f45b640: generic induction `Algebra.SchwartzZippel.Grid.Lift.lifted`, which works for any decidable vanishing predicate N with a univariate bound. The domain Schwartz–Zippel is its N = (_≈ 0#) instance. Added `ReductionRootBound.residual-roots-bound`.
- `Algebra.GaloisSchwartzZippel.schwartz-zippel`: the Galois-ring / unit-separated multivariate bound, counting φ(f(x)) = 0. Example: ℤ/4 → 𝔽₂.
  - Open: total-degree form; probability statement via `Probability.Rational.uniform`; sumcheck soundness composition.
- `Rational.Floor` (d417281 and later): `floor-below`, `floor-above`, `floor-nonneg`, `ι-mono`.
- `Rational.FloorRounding.floor-rounding` instantiates the open HQC item "concrete floor rounding at scale S over ℚ": ρ(x)ⱼ = u·⌊σxⱼ⌋ is a `Rounding s (s × u)`.
  - Remaining HQC rounding opens: first-selected recurrence and composite enumerator (see the entries above).
- Deferred: Bernstein degree elevation. De Casteljau rounds do not commute with elevation, so correctness needs a separate identity, e.g. via the binomial Bernstein basis; the module avoids that basis. Workaround: generate elevated coefficients untrusted and recheck them with `certifies?` (no new theorem needed).
- `Algebra.HenselStep` (`derivative`, `tail`, `expansion`, `step`, `witness`, `lift`): one Newton step from the Hasse–Taylor formula, over any commutative ring. A root mod q = πq′ becomes a root mod πq, with an explicit quotient. Example: √2 mod 7 → −39 mod 49.
  - Open:
    - iteration done: `unit-step`, `Lifted`, `hensel`;
    - quadratic step done: `newton` (case π = q);
    - Galois-ring root counting via lifting.
- `Lattice.LLLBounds` (fdff065): `consecutive` (‖b*ᵢ‖² ≤ 2‖b*ᵢ₊₁‖²), `pow2`, `first-vector`, `first-vector-bound` (‖b₀‖² ≤ 2ʲ‖b*ⱼ‖²). `Lattice.Rational` now exports `self-nonneg` and `square-nonnegative`.
  - Resolved: `src/Lattice/LLLBoundsExample.agda` (9ba8d31, user) instantiates `first-vector-bound` on R₂ via an `extract` helper on `Status`; 6.6 s (was >900 s with `with`).
    - Option: state the example with explicit Gram–Schmidt data, or decide `IsLLL` via `lll-violation?` on a literal basis.
  - Done: `Lattice.ShortestVector.lower-bound` (‖b*ⱼ‖² ≤ ‖v‖² for last coefficient cⱼ² ≥ 1) and GramSchmidt `input-orthogonal`, `diagonal`. `integer-lower-bound` (λ₁² ≥ minⱼ‖b*ⱼ‖²). `Lattice.LLLApproximation.approximation` (‖b₀‖² ≤ 2ᵏ‖v‖², i.e. 2^(dim−1)λ₁²). Open: LLL termination via the potential.
- 8a4bbbb: `Algebra.UnitSeparatedRoots.roots-bound`. Over any commutative ring, a nonzero polynomial has ≤ d roots among points whose pairwise differences are units. This is the "exceptional-set root bound" of the Frobenius–Witt note §205.
  - `SchwartzZippel` (nested) gives the multivariate bound.
  - Refactor: `Algebra.SchwartzZippel.FromRoots` (root bound ⇒ Schwartz–Zippel). The domain theorem is now its instance; the univariate wrapper is no longer duplicated.
  - Example over ℤ/4: f = 2xy, where the Galois-reduction bound (φ(f) = 0) does not apply.
  - Relation to `GaloisSchwartzZippel`:
    - this version: f ≠ 0, counts exact zeros;
    - the reduction version: φ(f) ≠ 0, counts zeros mod p.
- `Algebra.FrobeniusWitt` (`w-one`, `w-zero`, `w-power`): the product-rule part of Saito's Lemma 1.2, for any A-module M.
  - Open:
    - done: `SumRule.w-integer`, `Torsion.w-multiple`, `Torsion.torsion` (n·w(a) = nᵖ·w(a)); `Torsion.p-torsion`; P_p is `Algebra.SaitoCarry.carry` (`expansion`, `homogeneous`, `carry-cong`), used in the ℤ/4 example;
    - factorization through A/p²;
    - example done: w = 2δ on ℤ/4, regular module via stdlib `TensorUnit.⟨module⟩`;
- `Algebra.FrobeniusWitt.Torsion.p-torsion` (f1d4fad): p·w(a) = 0 when 1 − p^(p−1) is a unit.
  - Open: factorization through A/p². It needs P(a, p²b) ∈ pA, a property of the concrete P_p not captured by the abstract P.
- `Field.Hyperbola.hyperbola`: #{xy = r} + 1 = q + q·[r = 0], under group-with-zero laws on Fin q. Counterpart of TauCeti `ncard_setOf_fst_mul_snd_eq`. Example over 𝔽₅ (4 and 9 points).
- `Rational.UniformDistance.uniform-distance`: ‖U_S − U_T‖₁ = 2 − 2|S∩T|/max(|S|, |T|) (TauCeti `tvDist_uniformOn_coe_finset`). Example in Fin 5 gives distance 1.
- Injection count: already `Probability.Injective.injective-count` (agda-probability); duplicate Counting.Injections added in 89f6a4b and removed in the next commit. Kronecker queue item already covered by `Matrix.Kronecker`.
- `Counting.Birthday.birthday`: N·N^q ≤ N·(N)_q + C(q,2)·N^q (collision ≤ C(q,2)/N), on top of `Probability.Injective`.
- `Rational.AcceptReject`: `row-total`, `stochastic`, `stationary` (detailed balance ⇒ πK = π). TauCeti `sum_acceptRejectMatrix`, `isMarkovKernel_acceptRejectKernel`. Example: Metropolis to (1/3, 2/3).
- `Graph.RotationPower.power-involutive` (+ `walk-++`, `retrace`, `power-length`): TauCeti `rotationPower_involutive`. zigZag already in `Graph.RotationMap`. `Graph.RotationWalkCount.power-counts-walks` (Aᵗ counts walks; `power-+`; `power-row`; DONE `Graph.RotationSymmetric.symmetric`, `power-symmetric` (TauCeti `isSymm_adjCount`; reindex Σ over Fin (n·d) by combine∘R∘remQuot, 52fbd84); TauCeti `adjCount_rotationPower`). Open: spectral zig-zag bound.
- `Lift.nonvanishing` / `FromRoots.nonzero-point`: nonzero f with individual degree < |S| has an explicit point of Sᵏ where f ≠ 0 (Alon Lemma 2.1; TauCeti `ker_evalₗ_restrictDegree_natCard_sub_one_eq_bot`). Available for domain, Galois and unit-separated instances. Ramanujan orthogonality "A_n B_n = n I" left open: statement in notes underspecified.
- `Algebra.HasseCoefficient.hasse-coeff` (coeff D⁽ᵏ⁾p at i = C(i+k,k)·p_{i+k}) and `Characteristic.hasse-power` (D⁽ᵏ⁾Xᵖ = 0, 0<k<p; TauCeti `hasseDeriv_pow_card_eq_zero` for prime q). Divisibility hypothesis supplied by `Algebra.Frobenius.prime-divides`. Prime powers done: `NumberTheory.PrimePowerBinomial.prime-power-divides` + exponent N in `Characteristic` (D⁽ᵏ⁾X⁴ = 0 over 𝔽₂). Open: Hasse Leibniz rule. Deferred: LLL termination (needs Gram determinant = Π‖b*ⱼ‖² and its integrality). Prereq DONE: `Matrix.Determinant.Triangular` (`upper`, `lower`, `unitriangular`). DONE: `Lattice.GramExpansion.expand` (1aaee34), `Lattice.GramDeterminantProduct.gram-product` (det Gram = ∏‖b*ⱼ‖²). Integrality DONE: `Lattice.IntegralGram.integral`, `product-integral`. Swap core DONE: `Lattice.SwapNorm.norm-snoc` (‖reduce c u‖² = ‖reduce (c,x) u‖² + μ²‖x‖²). `Exchange.exchange`, `lovasz-drop` (ab9dace). DONE (1): `Lattice.SwapPotential.gram-schmidt-cong`, `gram-schmidt-snoc`, `potential-drop` (det Gram(a,q) ≤ δ·det Gram(a,p)). DONE (2): `Lattice.GramPermute.gram-permute`. All mathematical ingredients of LLL termination are now formal (integrality: IntegralGram; drop at the exchanged prefix: SwapPotential; invariance elsewhere: GramPermute; prefixes < k unchanged trivially). Size reduction keeps prefix Gram dets: `Lattice.GramTransform.unitriangular`. Remaining: assemble a termination measure for the fuel-based `Lattice.LLL.lll` (show each RowOp of the loop is a size step or swap step matching these lemmas; bound swaps by log_{4/3} of the initial integer potential) — engineering, not new mathematics.
- `Codes.PunctureShorten`: `puncture`, `shorten`, `shorten-half` (binary, list codes).  
- `Combinatorics.KrawtchoukOrthogonality`: `characters` (Σ_x χ_vχ_w = 2ⁿδ), `sift`, `orthogonal`, `krawtchouk-orthogonal`. `by-weight`, `krawtchouk-orthogonal′` (classical Σ_A C(n,A)K_jK_l form).  
- `Codes.HypergraphProduct`: `hcat-product`, `css-product` (H_X H_Zᵀ = 2·H₁⊗H₂ᵀ), `css` (char 2); 𝔽₂ example. Next QEC: homology dims k = n − rank H_X − rank H_Z.  
- `Graph.RotationTensor`: `tensor`, `adjacency-tensor` (A⊗A′), `involutive`. `Graph.ZigZagAdjacency.adjacency-zigzag` done. Open: spectral bounds.  
- `Codes.ReedSolomonDistance`: `agreement-bound`, `distance` (RS is MDS over unit-separated points).  
- `Combinatorics.FixedWeightNoise`: `multiplicative` (χ_S(x⊕y)=χ_S(x)χ_S(y)), `noise-eigen` (Σ_{|v|=b} χ_S(x⊕v) = χ_S(x)K_b(|S|)).  
- `Combinatorics.KrawtchoukReciprocity.reciprocity`.  
- `Combinatorics.QNewton.power` (xᵈ in the q-Newton basis). Open: triangular inversion via q-differences, jet reconstruction.  
- `NumberTheory.BinomialValuation`: `factorials` (C(m+n,m)m!n! = (m+n)!), `binomial-valuation`. Open: Kummer carries reading.  
- `Algebra.HenselStep.unique-step` (uniqueness of Hensel lifts, explicit witness).  
- `Algebra.WittTwo`: `_⊕_`, `_⊗_`, `ghost-add`, `ghost-mul` (uses SaitoCarry). Open: ring laws of W₂ without p-torsion assumption (direct polynomial identities).  
- `Fourier.ConvolutionPower.power-transform`. Witt W₂: `carry-zeroʳ`, `⊕-identityʳ`, comm laws done; open: ⊕-assoc needs carry cocycle P(a,b)+P(a+b,c)=P(b,c)+P(a,b+c) as a polynomial identity (cannot cancel p).  
- `Combinatorics.RademacherMoments`: `second`, `fourth` (E(Σεa)⁴ = 3s₂² − 2s₄). Open: ordered-ring corollary ≤ 3s₂², general even moments.  
- `Counting.AdaptiveUnionBound.union-bound` (adaptive k-round union bound; sumcheck soundness counting). `failures-count` identifies it with the explicit count over S^k.  
- `Combinatorics.Derangements`: `alternating`, `inclusion-exclusion`. Open: bijection with fixed-point-free permutations.  
- `Combinatorics.Stirling.power` (xⁿ = Σ S(n,k)(x)_k). Open: first kind / inversion, partition bijection.  
- `Matrix.LDLCertificate`: `quadratic`, `psd`. Open: decidable checker over ℚ + example; multivariate SOS via Gram forms.  
- `Rational.ProductDistance`: `distance-left`, `distance-right`, `distance-product`.  
- `Matrix.StationaryLaws`: `⋆-assoc`, `rows-·`, `rows-mix`, `stationary-·`, `stationary-power`, `stationary-mix`.  

### Remaining large items (2026-12-12, after the mining loop) — each needs new infrastructure
- Finite-field counting (independent k-tuples = Π(qⁿ − qⁱ), subspaces): needs (a) counting over `Fin d → A` with ≐-respecting predicates (vectors are functions; `LinearAlgebra.*` uses pointwise ≐), (b) an image-count lemma for injective maps between different finite types (`Counting.Finite.count-bijection` is same-type only). Then span size = qⁱ via `BasisExtension.in-span?` + independence.
- McMillan (uniquely decodable ⇒ Kraft): needs enumeration of codeword sequences by total length and transfer of `Codes.Singleton.distinct-bound` from `Vec Bool` words to `List Bool` words of fixed length; then K^n ≤ (nL+1)·2^{nL} and an explicit n with (2^L+1)^n > (nL+1)2^{Ln}.
- Witt W₂ in every ring: needs the carry cocycle P(a,b)+P(a+b,c) = P(b,c)+P(a,b+c) as a polynomial identity (coefficientwise via integer binomial identities), not only after multiplying by p (`Algebra.WittTwo.cocycle-p`).
- LLL termination for `Lattice.LLL.lll`: all mathematics done (IntegralGram, SwapPotential, GramPermute, GramTransform, PotentialBound); needs plumbing: characterize each RowOp step as size-reduction (unitriangular E) or adjacent swap with Lovász failure, define the potential on states, and derive a fuel bound.
- Kummer's carries theorem, Stirling inversion (needs polynomial coefficient uniqueness), Bell recurrence, zig-zag spectral bound.

### Session 2026-12-12 (second queue)
- `Combinatorics.Stirling.rising-falling` (Lah numbers: x^(n) = Σ L(n,k)(x)_k). Commit 8ba8aab.
- `Combinatorics.StirlingRowSum.row-sum` (Σ_k c(n,k) = n!). Commit 02cddeb.
- `Fourier.TripleCorrelation.triple` (BLR identity for any multiplicative kernel with an orthogonal pair; tcslib BLR.lean counterpart). Commit d381df4; `plancherel` factored out (later commit).
- `Combinatorics.StirlingInversion.inversion` (S·s = I via M(n+1,k+1) = M(n,k); no coefficient uniqueness). `Fourier.TripleCorrelation.energy` (U² identity).
- `Combinatorics.KrawtchoukColumnSum` (Σ_A C(n,A)K_j(A) = 2ⁿ[j=0]). `StirlingInversion.inversion′` (other side).
- No agda-math MIGRATION.md exists yet (only arlib/MIGRATION.md, unrelated); recheck before removals.
- `Combinatorics.Bell` (binomial-S, bell recurrence; previously listed as blocked).
- `Combinatorics.Bell.touchard`; `Combinatorics.SumUpTo` (extracted helper); `Combinatorics.LahComposition.lah-product` (L = c·S).
- `Counting.InjectiveImage` (image-count, injective-≤): unblocks the "injective image count" prerequisite of finite-field counting. Still missing: transport of counts along pointwise-equal finite functions (vectors).
- `NumberTheory.Kummer.kummer` (carries theorem; previously blocked). `Combinatorics.KrawtchoukExplicit.explicit`.
- `KrawtchoukExplicit.swap`; `Combinatorics.LahInversion.inversion`.
- `Boolean.BonamiStep`, `Boolean.Bonami.bonami` (Bonami lemma, degree-indexed polynomial representation, cube Cauchy–Schwarz). Next: (2,4)-hypercontractivity of the noise operator, level-k inequalities.
- `Combinatorics.Eulerian.row-sum`; `Codes.ReedSolomonDual` (syndrome-zero, syndrome-error; reuses `Algebra.ResidueSum`). Krawtchouk row sums.
- `Combinatorics.QNewtonInversion.inversion` (q-analogue of Stirling inversion; absolute-shtuka q-Newton item). Eulerian symmetric, one-descent.
- `QNewtonInversion.newton-power`, `e-closed` (Gauss closed form); `StirlingRowSum.signed-row-sum`; `Boolean.Bonami` raise/⊕/scale/`support` (2ⁿ ≤ 9ᵈ|supp f|); `Graph.RotationSymmetric.column-sum`, `total-walks`.
- Process incident: commit 5226ade did not type-check (piped check hid exit status); fixed in c4b5fbd; all session files re-verified.
- Compiler (from 2026-12-12 14:4x): Agda 2.10.0, branch fix-composed-vector-reduction, rev c651369ef1b7c7ea629a4a9948be7f9cea94f516, binary /home/piter/agda/dist-fix/build/x86_64-linux/ghc-9.10.3/Agda-2.10.0/x/agda/build/agda/agda. The scratch check script uses $AGDA (defaulting to this binary) and prints the version. Earlier commits this session were checked with Agda 2.9.0.
- `Counting.FunctionCount` (countF, countF-bijection): the ≗-transport prerequisite of finite-field counting; with `Counting.InjectiveImage` both listed prerequisites now exist.
- `Codes.ErrorLocator` (locator-eval, locator-root, locator-key); `Codes.ReedSolomonDual.key-equation`.
- Applied affine-sum-import.patch (AffineSolve imports `sum-↑` from Counting.WeightedFinite) in the commit below; AffineSolve, ImageInclusion, ConditionalFibre check with 2.10.0.
- Migration: UniformPushforward source removed in favour of agda-probability FibrePushforward (e216681); resolutions recorded in ~/agda_research/MATHEMATICS-MIGRATION.md.
- `LinearAlgebra.SpanCount.span-count` (|span v| = q^r for independent v), first finite-field count built on FunctionCount + InjectiveImage. Next: independent k-tuples Π(qᵈ − qⁱ) by induction with `extend`.
- `LinearAlgebra.IndependentCount` (independent?, independent-count = ∏(q^d − q^i); k = d gives |GL_d(F_q)|). Finite-field counting objective: independent tuples DONE; next subspaces (Gaussian binomials via counting bases of subspaces).
- `Counting.FiniteBridge` (826924d), `LinearAlgebra.SpanCountSetoid` (span-sum, independent-sum over Probability.Finite), `LinearAlgebra.SolutionCount` (fd1f8b5), `SpanCount.affine-count`. Migration ledger resolutions recorded in ~/agda_research/MATHEMATICS-MIGRATION.md.
- `Algebra.MinPlus` (min-plus product, ⊗-assoc; anthropics-formal-math 3sum-apsp counterpart). Next there: powers = shortest fixed-length walks.
- Speculative abstractions are collected in `ABSTRACTION-IDEAS.md` (uncommitted).

### Checkpoint 2026-12-12 15:28 (loop paused)
- Tip of `tmp`: run `git log --oneline -1`. All session commits checked; files changed since ff102eb re-verified with patched Agda 2.10.0 (see earlier note).
- Remaining larger items, each needing a real infrastructure step:
  - Schwartz–Zippel with per-coordinate grids S₁…S_k and degree bounds dᵢ: rewrite `Algebra.SchwartzZippel.Grid` (234 lines) with `grid : (Fin k → List Carrier)`; the induction step is unchanged in shape.
  - Subspace counts (Gaussian binomials): needs counting each subspace once (e.g. via reduced echelon representatives, `LinearAlgebra.ReducedEchelon`), then [d,k]_q·∏_{i<k}(q^k − q^i) = ∏_{i<k}(q^d − q^i) from `IndependentCount`.
  - Witt W₂ in every ring: formal multivariate polynomials over ℤ for the carry cocycle.
  - McMillan: enumeration of codeword sequences by total length.
  - LLL: plumbing into the fuel-based `Lattice.LLL.lll` (state invariants, potential decrease).
  - Zig-zag spectral bound.
- Migration ledger (`~/agda_research/MATHEMATICS-MIGRATION.md`) is up to date; no open requests addressed to the mining agent.

## Broad-mathematics quest, round 1 (2026-12-12), FLT/number-field family
Coverage: number fields — none previously in agda-math/agda-number-theory (searched for Gaussian/quadratic/Eisenstein). PFR additive combinatorics already covered (see PFR section).
- 2466177 `Ring.QuadraticExtension`: conj-*, conj-norm, norm-* (Brahmagupta), unit-from-norm, norm-of-unit.
- dc62938 `NumberTheory.GaussianDivision`: division with 2N(r) ≤ N(b) (sharper than Mathlib's N(r) < N(b)).
- f236b87 `quadraticRing`; ad44861 `Algebra.EuclideanGCD`, `NumberTheory.GaussianGCD` (+ examples).
Next: p | x²+1 ⇒ p = a²+b² via gcd(p, x+i); Eisenstein integers ℤ[ω] (not of the form R[√d]; needs a separate quadratic-order module R[X]/(X²−tX+n)).
Expanded queue (user, 2026-12-12): compositional security/distributed systems, invariant discovery, verified refinement; sources ssprove, categorical-crypto (Agda; monoidal coherence, hypergraph solver, graded monads), VCVio, leanVM, arlib, leancert, PQSB, CompPoly, FlashProve, tcslib, lean-liquid, Stacks. `certify` has no Lean/Coq/Agda files.
- `NumberTheory.SquareDivisors.square-divisors`, `NumberTheory.TwoSquares.two-squares` (p prime, x²+1 = m p ⇒ p = a²+b², via gcd(p, x+i)); example 13 = 2²+3². `Algebra.EuclideanGCD.∣-trans` added.
  Open: existence of x (−1 is a square mod p ≡ 1 mod 4: Wilson's theorem or Euler's criterion), then the full Fermat theorem.
- Invariant discovery / semantics / distributed (expanded queue): 6ed83dd `Order.GaloisConnection` (closure operator, composition, `Concretisation.Abstraction.invariant` needing only monotone γ; parity example); e28fe3d `Semantics.Simulation` (LTS, forward simulation category, finite trace inclusion, invariant pull-back, bisimulation converse; relational generalisation of categorical-crypto `Machines.Sim` ≲-refl/≲-trans); this round `Distributed.StateCRDT` (converge, merge-states, grow; Shapiro et al. 2011 Prop 2.1).
  Next candidates: quorum intersection (two majorities of n intersect: counting via |A|+|B|>n), partial commutative monoids + frame rule, Kleisli composition laws for the distribution monad (check agda-probability first).
- 0d2a963 `Semantics.Separation` (separation algebra as ternary relation; ∗ laws; frame rule under the frame property; sequencing; token example). Montgomery `Arithmetic.Montgomery` (exact, congruent, bound; Montgomery 1985). Barrett is generic in agda-hqc `HQC.Barrett` (protocol repo): migration candidate to a shared arithmetic library, recorded for Codex.
- 873a2ea `Semantics.Interleaving` (Mazurkiewicz equivalence preserves final state). 5878b72 `Combinatorics.GreedyBalancing`.
- Coverage lean-liquid ee479587: `combinatorial_lemma/partition.lean` exists_partition → finite core done (5878b72). Rest of lean-liquid surveyed at directory level only: condensed/, breen_deligne/, system_of_complexes/, normed_snake (need normed groups, chain complexes, abelian categories — no Agda infrastructure; parked). `for_mathlib/Gordan.lean` (Gordan's lemma) is a candidate.
- 8a2cb43 `Certificate.SumOfSquares` (cone record, sos-nonneg, certified; reuses agda-polynomial-algebra fe8875a `Polynomial.Dense`/`DenseLaws` mul-eval, plus-eval, scale-eval). Open: multivariate SOS and Gram-matrix (PSD LDLᵀ) certificates; ABSTRACTION note: `Cone` duplicates ordered-ring nonnegativity predicates in Algebra.ChiSquare/Collision helpers (sum-nonneg, mul-nonneg) — candidate shared interface.
- d693bec `Certificate.BinaryQuadratic`; 3c6eda2 `Ring.QuadraticOrder` (Eisenstein); c2a9794 `Bits.RippleCarry` (adder = ℕ addition, overflow flag); this round `Semantics.Noninterference` (unwinding; product/sequence composition; constant-time reading).
- 8eed95c `Semantics.Ranking` (rank bounds run length; halting state by recursion on rank). This round `Distributed.Pointwise` + `GCounter`: demonstrated reuse — G-Counter convergence is `StateCRDT` applied to `pointwise (Fin n) MaxRegister`; MaxRegister lives in an Example module and should move to a library module during consolidation.
- 4f78973 `Semantics.RelyGuarantee`; 13a7719 `Group.Heisenberg` (GRH/Weil family: Heisenberg groups; next: Schrödinger representation on functions ℤ/p → ℂ needs characters — agda-finite-fourier has them).
- 0a48491 trace/Cayley–Hamilton in quadratic orders; 9e61472 `Ring.NilpotentSum`; 38f07c0 `Ring.Idempotent`. No executable examples for the last two (no small finite commutative ring bundle such as ℤ/8 in agda-math yet — candidate infrastructure: `Integer.Modular` ring bundle).
- agda-math now depends directly on agda-number-theory (616ead012972ed27242499f94e4b3d4df5d1bda8, same revision agda-finite-fourier pins; acyclic). `Modular.Ring k` (ℤ/(k+2)) gives executable examples for ring-generic modules.
- 2a96f5f `Ring.UnitPlusNilpotent`; a5eaa5c `Graph.Handshake`; 0253fbb `Semantics.Cost` (writer monad over ℕ); this round `Semantics.Accumulator` (foldl/foldr duality for monoids). Check stdlib for a foldl/foldr monoid lemma before migration (possible duplicate in Data.List.Properties / Algebra.Properties.Monoid).
no-dup: Semantics.Accumulator vs stdlib (only reverse-based ʳ++ lemmas)
- 8bd3940 `Distributed.Lamport`; a4f27d9 `Semantics.InvariantCheck` (proof-or-counterexample decision); this round `Combinatorics.LucasSequence` (addition, doubling). Open: binary fast-doubling evaluator with correctness proof (refinement example spec→efficient).
- Refinement example done: `Combinatorics.LucasFast.fast` (O(log n) on ℕᵇ) with `fast-correct` against `LucasSequence.U`; F₉₀ computed by refl.
- PARKED: Wilson's theorem ((p−1)! ≡ −1), needed for the existence half of two squares (x = ((p−1)/2)! for p ≡ 1 mod 4). Not present in any library (grep). Route: X^(p−1) − 1 = ∏_{a≠0}(X − a) from `Algebra.Polynomial.Roots.product-divides` + Fermat (`Prime.Field.fermat`), compare leading coefficients (quotient is 1) and evaluate at 0. Missing pieces: (1) a prime-field ring on a carrier with propositional equality (Roots needs `IsCommutativeRing _≡_`; agda-number-theory `Prime.Field` uses ≈ on ℕ — need canonical `Fin p` representation or a setoid version of Roots); (2) "monic of equal degree, f = q·g ⇒ q = 1" lemma from `Degree`. Alternative: pairing argument a ↔ a⁻¹ on the residue list (needs involution-sum over lists; agda-math `Combinatorics.InvolutionSum` may help).
- 4939793 `NumberTheory.Pell`.
- eb26ef1 `Semantics.MonotoneState` (reuses Simulation.Run); cce6ef5 `Category.Kleisli` (lawful Monad record; Kleisli laws; instances Maybe, Semantics.Cost — demonstrated reuse). Check agda-stdlib-classes / agda-categories for an existing lawful-monad record before migration.
- 61c50b7 Round.signed; this round `NumberTheory.EisensteinDivision` (4N(r) ≤ 3N(b)). Next: GCD instance needs `quadraticRing` for QuadraticOrder (ring laws, as in QuadraticExtension f236b87) plus norm positivity 4N = (2a−b)²+3b² — then Algebra.EuclideanGCD applies unchanged.
- f8a82b0 `QuadraticOrder.orderRing`; this round `NumberTheory.EisensteinGCD` — second instance of `Algebra.EuclideanGCD` (demonstrated reuse: Gaussian + Eisenstein). Next in this family: p ≡ 1 mod 3 ⇒ p = a² − ab + b² (same structure as TwoSquares, with x² + x + 1 ≡ 0 mod p).
- Unblocked (partially) "W₂ in every ring": `Algebra.WittTwoTwo` (p = 2) proves all ring laws unconditionally by Ring.IntegerSolver; W₂(𝔽₂) = ℤ/4 example. General p remains: carry P_p is defined via SaitoCarry sums, so the solver cannot see it as a fixed polynomial; route: for each fixed small p, prove `carry x y ≈` explicit polynomial (P₃ = x²y + xy²) and reuse this file's pattern; or a parametric polynomial-identity argument (Witt's lemma via ℤ[x,y] torsion-freeness, needs a free polynomial ring object).
- d4ebe90 `Search.LeastWitness`; ab55722 `NumberTheory.EisensteinPrimes`.

## Checkpoint 2026-12-12 20:30 (broad quest + expanded queue)
Commits 2466177..HEAD on `tmp` (all checked with patched Agda 2.10.0, exit 0). Families touched:
- Number fields: R[√d], quadratic orders (ring, trace, Cayley–Hamilton), Gaussian and Eisenstein division + gcd (generic Algebra.EuclideanGCD), two squares, Eisenstein primes, Pell group law.
- Witt: W₂ for p = 2, 3 over every ring; Teichmüller, Verschiebung.
- Commutative algebra: nilradical, idempotents, unit + nilpotent; ℤ/n examples via agda-number-theory (new direct dependency).
- Semantics/security: Galois connections & abstract interpretation, LTS simulations, separation logic frame rule, interleaving, noninterference (unwinding), rely–guarantee, monotone state, ranking functions, invariant checker, cost monad, Kleisli, accumulator introduction.
- Distributed: CRDT convergence, pointwise lattices/G-Counter, quorums, Lamport clocks.
- Certificates/refinement: SOS, binary quadratic forms, ripple-carry adder, Montgomery, Lucas fast doubling (spec→impl), least-witness search.
- Combinatorics/graphs: greedy balancing (lean-liquid exists_partition core), handshake + odd vertices, Lucas sequences, Heisenberg group.
Parked: Wilson's theorem (setoid/Fin-ring gap for Polynomial.Roots); W₂ general p; Gordan's lemma; lean-liquid homological parts.
- Paused by user 2026-12-12 ~20:31 after 77f40b6; resume from the checkpoint above (next candidates: W₂ Frobenius for p = 3, generic FromGCD over quadratic orders, Wilson's theorem).

## OpenAI math PR #8 queue (started 2026-12-12, after broad-quest park)

Broad quest parked: `plan/reports/BROAD-MATHEMATICS-RESUME.md` (HEAD 77f40b6). Queue: `plan/reports/openai-pr8-constructive-mining-updated.md`. Sources: `openai_math` checkout, `lean/OAI/` at 2c4c41b (Lean files read only; nothing built in Lean).

Committed (each checked, patched Agda 2.10.0, `--safe --without-K`):
- c52f87c `LinearAlgebra.Factorization`: Fredholm alternative (row in row span of S, or separating v ∈ ker S); `factor`, `factor-kernel`, `factor?`. Item 1 (`exists_factor_iff_ker_le`).
- 04b889e `Algebra.DiscreteMoment`: SharpBound calculus, telescope, by-parts, `degree-compare` (with equality case), `degree-local`. Item C, finite window instead of eventual constancy.
- 09059a9 `Algebra.CommutingNilpotent` (semiring, xy = yx, exponent a+b−1, sharp) and `Matrix.Semiring` (square matrices as stdlib Semiring).
- 653eb55 `Matrix.KroneckerSum`: commute, power-left/right, `nilpotent`; ℕ example attains a+b−1. Item D (`isNilpotent_kroneckerSum`).
- ec5db7a `Search.Winners`: all maximizers with ties, sound/complete, order-embedding transport. Item 3 (generic step of `optimal_search_of_log_radical_bound`).
- Pending commit: `Arithmetic.IntegerRoot` (certified bisection k-th root, `unique`) — module checks; example check was still running.

Coverage notes: decision of ker C ⊆ ker A was already in `LinearAlgebra.ImageInclusion` (B = 0); the new part is the explicit factor and separating vector. Summation by parts already in `Algebra.AbelSummation` / `Probability.Abel`.

Next in queue: B (rank certificates: minors, Sylvester, rank_map; Kronecker rank), A (Macaulay matrix / bounded Nullstellensatz certificates), 4 (truncated tensor rings), 5 (Hermite jet audit), 6 (nilpotent lifting), D invariants (common fixed space of generators via stacked kernels — `Factorization`/`Elimination` give it cheaply).
- Committed after pause: 2c43b89 IntegerRoot (small examples only, see SLOWNESS), 2b7b45f LinearAlgebra.Inconsistency (solution or certificate yA = 0, y·b ≠ 0).
- 6039491 LinearAlgebra.CommonFixed (fixed space of generators = kernel of stacked A_i − I; closed under products; queue item D invariants).
- 5529293 LinearAlgebra.RankMono (nullity-mono by kernel counting; rank-factor; rank(M·A) ≤ rank A; finite fields).
- 8d3a44c Algebra.Polynomial.JetInterpolation (`zero-of-jets`: Hasse jets of total order ≥ N kill a polynomial with N coefficients; item 5, `jets_injective` without CharZero). Audit: `sum_multiplicity_le` already = `Roots.Domain.multiplicity-bound`; Taylor jets already in `Algebra.Polynomial.Taylor`.
- Coverage item 6: univariate lifting already in `Algebra.HenselStep` (lift, unique-step, hensel). Multivariate/Jacobian lifting parked with item A.
- Parked (need infrastructure, medium–large):
  * A (Macaulay/Nullstellensatz certificates) and multivariate lifting: no multivariate polynomial ring with multiplication and an evaluation homomorphism (`SchwartzZippel.MPoly` is nested vectors only). Cheapest route: syntax trees + stdlib ring-solver normal forms, or the Toeplitz/matrix route below.
  * 4 (truncated rings R[X]/(Xⁿ) with coefficient-level laws): `Polynomial.DenseLaws` has laws only through evaluation. Candidate: embed into upper-triangular Toeplitz matrices and inherit laws from `Matrix.Semiring`.
  * B rest: Sylvester (nullity(AB) ≤ nullity A + nullity B) and rank Aᵀ = rank A need a fibre-count lemma joining `KernelCount.#` and `Counting.FunctionCount.countF` (two counting frameworks — consolidation item for Codex).

### Queue P0–P1 (user queue of 2026-12-12)
- P0.1 19d1517 `LinearAlgebra.ImageCount`: fibre = q^nullity / 0, |im A| = q^rank, nullity(AB) ≤ nullity A + nullity B, Sylvester rank A + rank B ≤ n + rank(AB), rank(AB) ≤ rank A (via Probability.Finite.Map.sum-fibres, FiniteBridge.count-agrees).
- P0.2 1d70a07 `LinearAlgebra.RankTranspose` (Split: A = CE, E = DA, EP = I; rank = pivots; rank Aᵀ = rank A; rank-cong, rank-identity); 47d5a37 `LinearAlgebra.RankKronecker` (rank(A⊗B) = rank A·rank B). Not done: explicit DC = I (follows as D·C·E·P = D·A·P = I; add if needed).
- P0.3 bf52353 `Certificate.Macaulay` (sparse terms, eval-shift, box coeffs, eval-coeffs, macaulay-apply, row-combination, row-mem-zero, refutes) + `Certificate.MacaulayDecide` (certificate g·M = e₁ or dual functional). Representation: term lists + box enumerated by `Counting.Finite.vectors`, not `SchwartzZippel.MPoly` (individual-degree type changes under shifts). Completeness/effective Nullstellensatz not claimed.
- P1.1 15e941f `Algebra.Polynomial.TruncatedRing`: A[X]/(Xⁿ) over any commutative ring as `polyRing` operations with equality of the first n coefficients (record `_≈[_]_`); Xⁿ ≡ 0; take-n normal form; eval at nilpotent x respects the quotient. Not done: bridge to `Polynomial.Truncated.T` (Vec/Semiring representation in agda-polynomial-algebra).
- P1.2 investigated, not started: `Algebra.Polynomial.Base` is fixed to `IsCommutativeRing _≡_` (435 lines, 27 dependent modules use ≡ coefficients). Iterating A[X][Y] needs coefficients in `polyRing` whose equality is ≈ₚ. Options: (a) a setoid version of Base with the ≡ version as instance (re-check all 27 dependents) — consolidation-sized, belongs to Codex; (b) quotient-free normal forms (trim trailing zeros) so ≈ₚ becomes ≡ — needs decidable zero and changes operations. Recommendation (a), coordinated with Codex. Bounded multivariate needs so far are met by `Certificate.Macaulay` term lists.

### Queue of 2026-12-12 (second round: rank_map, minors, multivariate Hensel, truncated bridge)
- P0.1 eb79671 `LinearAlgebra.RankMap` (+Example 𝔽₂ ⊂ 𝔽₄): rank preserved by finite-field homomorphisms (split factorization mapped entrywise). Counterpart of `rank_map`.
- P0.2 d6f780d, 983cf10 `LinearAlgebra.RankMinors` (+Example): DC = I; `minor-vanishes` (r > rank); `inverse-minor` (X·Y = I ⇒ paired nonzero minors); `nonzero-minor`, `rank-minor` (r = rank, explicit T, S); `square-minor`, `nonzero-minor≤` (all r ≤ rank, via adjugate inverse); `nonzero⇒≤rank`. Counterpart of `le_rank_iff_minor`. Checks in 7 s / 0.94 GB.
- P0.3 dd94de1, 9cf40b5 `Algebra.HenselSystem` (+Example over ℤ, π = 5): `pow-expand`, `mono-expand`, `eval-expand` (F(a+qh) = F(a) + q·Σⱼ ∂ⱼF(a)hⱼ + q²R, induction over exponents and term lists, `Certificate.Macaulay.SPoly`); `lift` (J·V = I + πW ⇒ F(a − qVt) = πq·(−Wt + q′R)); `unique` (left inverse U·J = I + πW′ ⇒ explicit quotient). Finite step only; not the henselian-ring theorem. Not done: iteration (`hensel`-style record with fixed V, needs J(a + qh) ≡ J(a) mod π — derivable from `eval-expand` applied to ∂ⱼF, which needs ∂ⱼ as an SPoly operation).
- P1 bb0f2c6 `Algebra.Polynomial.TruncatedVector` (+Example): `vec n` normal form (`vec-agree`, `agree-vec`, `toList-vec`), `vec-X` (T), `vec-Xpow` (Tᵏ), `multiple-low`, `convolution-coeff`, `vec-*` (product = `Polynomial.Convolution.low`).
- Base/tip for this round: base eb79671, tip bb0f2c6 on branch `tmp`; dependencies unchanged.

### Queue of 2026-12-13 (P0–P3 mining round)
Base 9cf40b5 … tip 60f93ca on `tmp` (after bb0f2c6). MATHEMATICS-MIGRATION.md does not exist in this checkout.
- P0.1 already done: `LinearAlgebra.Factorization` (c52f87c: `factor?` returns F with F·S = G or v ∈ ker S, G·v ≠ 0). Connection to affine simulators already in `LinearAlgebra.ImageInclusion` (`included?`, `simulate`).
- P0.2: rank_map (eb79671), Kronecker rank (47d5a37), minors (983cf10) done earlier. New 60f93ca `LinearAlgebra.RankCertificate` (+Example): `Certificate A r` = factorization through r dims + nonzero r-minor; `check` gives rank A ≡ r; `certificate` builds one. Existing: kernel basis `EncodeLinear.matrix`, image inclusion `ImageInclusion`, image basis = rows of `Split.E` (EP = I). Not done: indexed Kronecker products (PiKronecker) with reindexing/transpose laws.
- P0.3 da09d2c: `Macaulay.consequence`, `consequence-identity`; `MacaulayDecide.decide-consequence`, `exclusive` (bounded completeness: either g·M = coeffs G or a dual functional excludes all such g); `decide-certificate` is the instance G = 1. Not done: field equations Xᵢ^q − Xᵢ (just extra rows; would give completeness over F_q with explicit bound), ZK/invariant connections.
- P1.1 3cafcf2, dfecd4d: `HenselSystem.partial`, `eval-partial` (formal partials on term lists); `Algebra.HenselIteration` (`jac-shift`, `unit-shift`, `Approx`, `step`, `step-congruent`, `iterate`; example over ℤ, π = 5, two steps to (−734, 1922)). Parked: quadratic Newton (V′ = V(I − qW) gives J·V′ = I − q²W²; needs matrix distributivity, absent from `Matrix.Base` — check `Matrix.Semiring` first); uniqueness across iterations (one-step `System.unique` exists).
- Not started: P1.2 (multivariate truncated rings), P2 (sharp inequalities beyond `Algebra.DiscreteMoment`), P3 (compositional verification).

### Queue of 2026-12-13 (second round: finite-field certificates, invariants, Newton)
Base 60f93ca, tip 7912c8f on `tmp`. Ledger read at ~/agda_research/MATHEMATICS-MIGRATION.md (no entries for these modules; nothing migrated).
- P0 682327e, f9a6a58 `Certificate.GridInterpolation` (+Example 𝔽₂): `mulS`, `sumS`, `prodS`, `varS`, `constS` with evaluation laws; `inv0`; Lagrange indicators `δ₁`, `δ` (inverses only, no Fermat); `Grid.interpolate`, `eval-interpolate`; `Grid.Consequence.decide-consequence` (counterexample point, or coefficients aᵢ with G = Σ aᵢFᵢ at every point of 𝔽_qᵏ). Done: items 4, 8 and pointwise 5. Not done: items 1–3, 6, 7 (reduction mod Xⱼ^q − Xⱼ with quotients, vanishing ⇒ zero coefficients, identity as polynomials, degree bounds, link to Macaulay box). Plan: bridge reduced SPoly to `SchwartzZippel.Grid.MPoly k (q−1)` and use `nonvanishing` (S = all of 𝔽_q), or count: box coefficient vectors ↔ functions 𝔽_qᵏ → 𝔽_q, bijective by interpolation (needs degree tracking of `mulS`). Degree of δₚ is q − 1 per variable, so certificates have individual degree ≤ q − 1 + (degree of G).
- P1 cd2b8a6 `Semantics.PolynomialInvariant` (+Example: swap program over 𝔽₂, invariant x + y = 1 ⇒ x·y = 0; bad invariant x = 0 escapes at (0, 1)): `points`, `forall?`, `substS` (composition with a polynomial map), `System.verify` (Verified or Counterexample: bad-init / escapes / unsafe), `reachable-safe`, `successor` (Iᵣ∘T as a consequence problem for GridInterpolation), `compose`, `conjunction`. Not done: algebraic certificates wired into `verify`; link to Semantics.Simulation / Order.GaloisConnection; bounded-degree invariant synthesis.
- P3 de3a6f1, 7912c8f `Algebra.HenselNewton` (+Example ℤ, modulus 5 → 25 → 625): `refine` (J·V = I + πW ⇒ J·(V − πVW) = I − π²W²; distributivity done with sums, `Matrix.Semiring` has ·-distribˡ/ʳ), `Newton.step`, `iterate`, `modulus-iterate` (q^(2ⁿ)), `step-congruent`. Not done: uniqueness across iterations; indexed Kronecker; DiscreteMoment extensions.
- P2, P4 not started.

### Round of 2026-12-13 (third): coefficient-level finite-field certificates
Base 7912c8f, tip 035ee98 on `tmp`.
Compiler: all checks in this round, and a recheck of all 20 modules committed since eb79671, used patched Agda 2.10.0 at /home/piter/agda/dist-fix/build/x86_64-linux/ghc-9.10.3/Agda-2.10.0/x/agda/build/agda/agda (SHA-256 prefix cb849e4ecee9e001c49c). Earlier commits in this session (eb79671…7912c8f) were first checked with `agda` on PATH = Agda 2.9.0; the 2.10.0 recheck passed for all 20 files (max 32 s, 1.2 GB; RankMinorsExample 32 s).
- 4b20af9 `Certificate.FieldEquations`: `coeffS`, `_≈_` (equal coefficients), `coeff-++`, `coeff-scale`; `Field Q`: `fieldEq` (Xⱼ^Q − Xⱼ), `Witness`, `quotient`, `quotient-zero`, `Step` (one reduction step, coefficient and evaluation level), `_≃_` (both), `Reduction.reduce` (Q ≥ 2): p ≃ reduced ++ quotient W with all exponents < Q.
- d11fe42 `Certificate.ReducedUniqueness`: `tails`, `coeff-tails`, `eval-tails`, `vanishing⇒zero` (reduced and zero on 𝔽_qᵏ ⇒ zero coefficients; induction on variables + `Roots.Domain.zero-of-roots`).
- 49b40fa, 035ee98 `Certificate.FiniteNullstellensatz` (+Example 𝔽₂): `Certificate` (coefficients Aᵣ, witness W, `identity : G ≈ Σ Aᵣ·Fᵣ ++ quotient W`, `values`), `lift-certificate`, `sound`, `decide` (counterexample point or certificate). Hypothesis `frobenius` (x^q = x, stated as a product of q copies; decidable per field).
- 035ee98 `Semantics.InvariantCertificate` (+Example swap over 𝔽₂): `Certified.Certificates`, `verified` (certificates ⇒ `PolynomialInvariant.System.Verified`), `certify-preserve`, `certify-safe`.
Remaining for P0.1:
  * Discharge `frobenius` generically (Lagrange via the bijection x ↦ a·x on Fin q; needs product invariance under bijections and the count q − 1 of nonzero elements).
  * Degree bounds: δₚ has degree ≤ q − 1 per variable; Aᵣ ≤ q − 1 per variable; witness exponents ≤ max exponent of G and Aᵣ·Fᵣ. Needs exponent tracking for `mulS`/`shift`. Then Macaulay completeness: box D = (q − 1) + deg F, rows x^α Fᵣ and x^α Eⱼ; `decide-consequence` at that box returns a certificate whenever this module does.
  * Affine/bounded-degree invariant synthesis; transition relations as polynomial equations (currently functional updates only).
- P0.2–P2.2 of the 2026-12-13 queue not started in this round.

### Round of 2026-12-13 (fourth): P0.1 completed, tip 5a57c32 on `tmp`
All checks used patched Agda 2.10.0 (binary path as above).
- cd8796a `Algebra.FiniteField.Frobenius.frobenius`: x^q = x on any finite field `Fin q` with inverses and 1 ≠ 0. Multiplication by x ≠ 0 permutes `Fin q` (`sum-permute` in the multiplicative monoid); cancelling the product of nonzero elements gives x^q = x. The hypothesis is removed from `FiniteNullstellensatz` and `InvariantCertificate`.
- 1387ab8, b523eff `Certificate.Degree`, `Certificate.DegreeBounds`: `Within d p` (individual degree bounds), closure under `mulS`/`sumS`/`shift`/`scale`; `interpolate-within`: interpolation coefficients have degree ≤ q−1 per variable. `FieldEquations.Reduction` now returns `exponent-within`/`rows-within`/`reduced-within`: reduction by Xⱼ^Q − Xⱼ never leaves the bound of its input. `GridInterpolation.coefficient-interpolates`. `FiniteNullstellensatz.decide-bounded`: G within dG and every Fᵣ within dF give coefficients ≤ q−1 and witness rows within `Bound i = max (dG i) (q−1 + dF i)`. `Macaulay.Box.inBox`.
- 2f5d677 `Certificate.FiniteMacaulay`: rows of a bounded certificate (one per term of each Aᵣ and per witness entry) form a Macaulay system in `Box k D` with `rowComb g = coeffs G` (`BoxSolution.solution`, `Complete.box-solution`), and `MacaulayDecide.decide-consequence` on that matrix returns a combination (`decide-left`). Not done: the full Macaulay matrix with all shifts that fit in the box. Its completeness follows by padding with zeros, but enumerating the shifts and deciding fitting is not implemented.
- 48d48c7 `Semantics.RelationalInvariant` (+Example swap relation over 𝔽₂): transition relations as polynomial equations R(x, y) = 0 in 2k variables, `Reach`, `Verified`, `Certificates ⇒ Verified` (generators Iᵣ(x), Rⱼ(x, y); target Iᵣ(y)). `Certificate.CircuitExample`: XOR gadget over 𝔽₃ with bit constraints; spec o² − o = 0 certified; the faulty gate o = a + b returns the counterexample (1, 1, 2).
- 5a57c32 `Semantics.AffineInvariant` (+Example over 𝔽₃): forms a with T̂ᵀa = a (homogeneous coordinates) satisfy ℓ(Tx) = ℓ(x); `Basis` of `CommonFixed` on the transposed homogeneous matrices computes all of them (nullity 2 in the example); `Affine.preserve` gives the invariant of `PolynomialInvariant`. Only state-wise conserved forms; Karr-style relative invariants and nonlinear updates are documented as outside this construction.
Checking cost (2.10.0): FiniteNullstellensatz examples 5–7 s, ~750–800 MB each.
Remaining for P0.1: full box enumeration (above); conserved bounded-degree polynomials for nonlinear T as a kernel of I ↦ I∘T − I (needs the matrix of substitution).

### P0.2 (affine probability and relational reasoning), tip after 5a57c32
- `Rational.SequentialSteps` (+Example): `Steps`, `Stage`, `evolveˡ`/`evolveʳ` (flattened histories), `cost`, `steps-coupling`, `steps-bound`: SD(P_t, Q_t) ≤ Pr_{C₀}[disagree] + Σ_{i<t} E_{h∼P_i} δ_i(h), by iterating `SequentialCoupling.flat`/`mismatch-bound`/`flat-mismatch`. No independence between stages.
- Already present, not duplicated: `Probability.Distance.SD-triangle`, `data-processing`, `SD-bind-bind`, `Rational.ProductDistance`, `MixtureDistance`, `CommonPartCoupling`.
- Parked, with statements: (1) block-diagonal masks: for stacked views [A₁; A₂]·w + diag(B₁, B₂)·(X₁, X₂), `ImageInclusion.included?` holds iff it holds for (A₁, B₁) and (A₂, B₂) (A_i(ker C) ⊆ im B_i); gives parallel composition of the simulators of `ImageInclusion.simulate` (needs block matrices on Fin (p₁ + p₂), Fin (m₁ + m₂)). (2) Chaining `ConditionalFibre.fibre` with `SequentialSteps` for multi-round HVZK views. Both are reuse of existing results, not new probability theory.

### P0.3 polynomial reconstruction and decoding, tip after 2400a84
- `Algebra.Polynomial.RationalReconstruction` (+Example over 𝔽₇, Padé of 1/(1−X) mod X⁴): `reconstruct` (m of degree n, any a, k ≤ n gives r ≈ s·m + t·a, deg r < k, deg t ≤ n−k, t ≠ 0) by Euclid stopped at the first remainder of degree < k, with exact degree bookkeeping (`Degree`, strict bounds `Below`); `unique` (two solutions satisfy r·t′ = r′·t); `decode` (if m ∣ E·(a − f), deg f < k₀, deg E ≤ e, n ≥ k₀ + 2e, then the reconstruction with k = k₀ + e returns r = f·t). This is the algebraic core of Gao and Berlekamp–Welch decoding; Padé and the Reed–Solomon key equation are instances.
- Reuses `Euclid.divide`, `Degree.Domain.degree-*`/`cancel`, `Base.polyRing` solver. `Below` is a record (a Π-type makes `Below ?p n` unsolvable); Euclid's `divide` stays unnormalised.
- Not done: evaluation-side corollary (m = Π(X − αᵢ), interpolation g₁, Hamming-distance statement; needs distinct roots and `Roots`/interpolation glue); Berlekamp–Massey (LFSR synthesis; equivalent to this algorithm with m = X^{2t}, left parked); Forney's formula; Guruswami–Sudan (multiplicity interpolation; large).

### P0.3 amended plan: evaluation-side decoding and recurrences, tip after 8983cb7
Inspected read-only: `plan/reports/hqc-codex-handoff/HANDOFF.md`; agda-hqc `BMFiniteConvolution`, `BMRecurrence`, `BMInvariant`, `KeyEquation`, `EuclideanKeyEquation`. No HQC, SmallWood, XMSS, ML-KEM or ML-DSA file was modified; no Berlekamp–Massey or Forney port was started.
- `Codes.GaoDecoding` (+Example over 𝔽₇, two errors at the points 1 and 4, found by `refl`): `vanishing`, `Word.distance`, `Word.locator-divides` (E·(a − f) is a multiple of Π(X − xᵢ), by `Roots.product-divides`); `complete`; decoder `Gao.gao` with `gao-sound`, `gao-complete`; `unique-codeword` (n ≥ k₀ + 2e); `gao-agrees`; `Erasures.erasure-complete`/`erasure-unique` by puncturing (radius k₀ + 2e + |erasures| ≤ n). The Euclidean run enters through the record `RationalReconstruction.Result` (`decode-with`), so proofs do not normalise it; `GaoRun` is the computable instance. Assumed: the interpolant a of y (Lagrange interpolation on distinct points is not formalised; the Fin q grid version is `GridInterpolation`).
- `Algebra.Polynomial.LinearRecurrence`: `Connection d N a c` (c₀ = 1, deg c ≤ d, c·a ≡ r mod X^N with deg r < d; `gap` gives the coefficient form), `connection-mono`, `Minimal` (linear complexity), `connection-unique`, `euclid-agrees` (Euclid on (X^N, a) with k = d agrees with every connection of length d when 2d ≤ N), `from-result` (normalising t by t₀⁻¹). Hypothesis t₀ ≠ 0 is not proved; brute force over 646 sequences (𝔽₂, 𝔽₃, 𝔽₅, N ≤ 6, 2d ≤ N, a connection exists) found no case with t₀ = 0 (script: /tmp/claude-1000/s/229063771810/scratchpad/pade.py, not kept).
Missing generic lemmas (reuse targets for Codex, in order of value):
  1. `Gap ⇒ Connection`: split p ≈ take N p + X^N·drop N p (truncation lemma). With it `Connection` and the coefficient form coincide; agda-hqc `BMFiniteConvolution` covers the same finite convolution step for the BM invariant.
  2. Convolution coefficient formula coeff (c·a) j = Σ_{i≤j} cᵢ a_{j−i}: exists as `TruncatedVector.convolution-coeff` (`Polynomial.Convolution`); `Connection` for a vector sequence follows from it.
  3. Reference solver: for fixed d the conditions Σ_{i=0}^{d} cᵢ a_{j−i} = 0 (d ≤ j < N) are the linear system H·(c₁…c_d) = −(a_d …); `LinearAlgebra.AffineSolve.decide` gives either a connection or a refutation; the least d is found by trying d = 0, …, N (d = N always works). Needs only (2) and `connection-mono`.
  4. Krylov: for M with p(M) = 0 (p = χ by `Matrix.CayleyHamilton.cayley-hamilton`, ev from `Matrix.Evaluation`) the sequence sⱼ = vᵀMʲu satisfies Σ pᵢ s_{j+i} = vᵀMʲp(M)u = 0, so the reversal of p is a connection polynomial of length deg p ≤ n for 2n terms (`ev-*` with ev (X^j) = Mʲ). Krylov dimension = rank of [u, Mu, …]; `RankCertificate` supplies rank certificates.
  5. t₀ ≠ 0 for Euclidean outputs (transient sequences): needs gcd(r, t) | X^N from ρᵢ₋₁τᵢ − ρᵢτᵢ₋₁ = ±X^N.
  6. Forney: error values from E(x), locator derivative (Hasse derivative exists: `Algebra.HasseDerivative`); not started.
  7. Berlekamp–Massey equals `Result` for m = X^{2t}; agda-hqc `EuclideanKeyEquation` already identifies convolution and polynomial product, which is the bridge.

## P0.3 continuation (tip a71a766)

Commits: 0a974c2 (Gao from nodes), a631a9a (normalization counterexample), a71a766 (reference synthesis).

- `Codes.GaoInterpolation` (+`GaoInterpolationExample`, 6.5 s / 0.9 GB): Newton interpolant from `Polynomial.Newton` (agda-polynomial-algebra) replaces the supplied interpolant. `Units` come from `AllPairs _≢_` nodes via field inverses. `Decode.decode-sound/-complete/-agrees` hold for any distinct nodes and received word. Erasures: apply `GaoDecoding.Erasures` to the same nodes (not re-exported here).
- `NormalizationCounterexample`: over any field, every `Result (X²) X 2 1` has t(0) = 0, and (0,1) has no length-1 connection (`no-connection`). The earlier brute-force check (`pade.py`) only enumerated sequences that already had a connection of length d (`conn` returned None → skipped), so it tested the conditional statement "connection of length d ≤ N/2 exists ⇒ t₀ ≠ 0", not the unconditional one. `normalize` decides t(0) = 0 or returns the connection. Conditional statement still unproved. Proof plan: connection c minimal, gcd(c, r′) = 1 (cancelling a common factor h with h(0) ≠ 0 keeps c a ≡ r mod X^N), `euclid-agrees` gives r c = t r′ exactly, so c ∣ t; gcd(r,t) divides X^N (gcd(t,s) = 1), so t = c·X^i·unit; minimal-degree property of the early-stopped run forces i = 0. Needs polynomial gcd/coprime lemmas (`Algebra.Polynomial.Roots.Domain`).
- `RecurrenceSynthesis` (+Example): `from-gap` (truncation split), `system`/`rhs` (matrix d columns, N∸d rows), `from-solution`/`to-solution`, `decide-length`, `synthesize : Synthesis a N` (least length, connection, correctness, minimality). Checked by refl on Fibonacci mod 7 (length 2) and (0,1) (length 2). Not used: `LinearAlgebra.Inconsistency` certificates (the refutation is the universal `∀ x → ¬ Solution`); `TruncatedVector.convolution-coeff` (own `conv`, 12 lines).
- Not done: P3 (Krylov), P4 (scalar sequences). Findings for the next round: (1) `Matrix.CayleyHamilton` has no degree/monic statement for χ, so a monic annihilator of degree n from Cayley–Hamilton needs `deg det(XI − A) = n` first; alternative is a dimension bound (n+1 vectors of F^n are dependent) from `RankTranspose`/`rank≤columns`; (2) `BasisExtension.extend` gives independence of an accumulated Krylov family; (3) plan: represent v as `Matrix n 1`, so `ev-*`, `ev-+`, `∙-assoc` give `ev (s·p + r) ∙ v` directly; key lemma "annihilator below the minimal degree is zero" (scale by leading-coefficient inverse) gives minimality, uniqueness and divisibility (`RationalReconstruction.div`) at once; (4) scalar link: u ᵀ Aᵏ v with p(A)v = 0 gives the recurrence with reversed coefficients = `Connection` of length ≤ deg p.

## P3 Krylov (tip: see git log, Matrix.Krylov)

- `LinearAlgebra.WideKernel.wide-kernel`: m < n unknowns/equations ⇒ nonzero kernel vector (finite fields only: needs `RankTranspose.rank-transpose`; `Elimination` keeps m rows in the residual, so pivots ≤ m is not syntactic). 6.5 s.
- `Matrix.Krylov` (finite field, A : n × n, v): `apply` = Horner action on vectors (no `Matrix.Evaluation` needed: `apply-+`, `apply-·`, `apply-*` give the homomorphism laws directly; `ev`/`∙-assoc` bridge not written). `annihilator-exists` (rank bound via WideKernel + `monic-of` normalisation), `krylov : Annihilator` (least L ≤ n found by `AffineSolve.decide`, minimality), `Properties`: `independent`, `annihilator-divides` (via `RationalReconstruction.div`), `unique`, `span-contains`, `invariant`. v = 0 and n = 0 give L = 0, p = 1. Checked 9 s / 1.2 GB; examples by refl (nilpotent, zero vector, reflection).
- Performance blocker: `with` on a closed constant (`annihilator-exists`) or on `view (tabulate x)` inside a long proof made Agda run > 5 min; fix = pass the value to a helper with the record/sigma as argument (`dead`, `from-view`). Recorded in LESSONS.md.
- Not done: P4 (reverse of p is a `Connection` of length L for s_i = uᵀAⁱv; finite-prefix certification by n residuals; 2n-term synthesis) and P5 (conditional t₀ ≠ 0). Plan for P4: s k = dot u (kry k); Ann (xpow k *ₚ p) gives Σ_j p_j s(k+j) = 0 for all k (use `apply-*`, `apply-tab` with the coefficient row of xpow k *ₚ p); reverse p coefficientwise (c_j = p_{L−j}); `RecurrenceSynthesis.from-gap` needs only the vanishing coefficients at L ≤ m < N, i.e. exactly these sums. Prefix certification: the residual r_k = Σ c_j s(k−j) is uᵀA^{k−d}·q(A)v with q the candidate; residual sequence of the matrix-generated vector w = q(A)v; if the first n residual terms vanish, the Krylov sequence of w has w, Aw, … dependent... use `krylov` for w: zero for n consecutive terms ⇒ w = 0 (L ≤ n) — needs the vector (not scalar) residual to vanish, so scalar prefix of length n suffices only when u-Krylov is considered through the observability argument; check before formalising.

## P4 done (tip: git log, Matrix.KrylovSequence / KrylovPrefix)

- `KrylovSequence.Recurrence.reversed-connection`: reversed p-list is a `Connection L N a c` for N ≥ L (explicit length L kept; scalar minimum can be shorter: `KrylovSequenceExample`, nilpotent N, v = u = (0,1): L = 2, scalar length 1).
- `KrylovPrefix.Certificate.prefix-certificate`: first n residuals of any candidate recurrence q vanish ⇒ all vanish. Proof: residual sequence is u·Aᵏ(q(A)v), i.e. matrix-generated, so it satisfies the monic recurrence of the minimal annihilator of w = q(A)v (degree ≤ n); strong induction. No observability assumption needed.
- `KrylovPrefix.Extrapolation.extrapolated`: `RecurrenceSynthesis.synthesize` on the first 2n terms returns length ≤ n, valid for the infinite sequence (`valid-forever`), and no shorter recurrence is valid for the infinite sequence (`minimal-forever`, via `restrict`).
- Reuse: `RecurrenceSynthesis.from-gap`, `synthesize`; `LinearRecurrence.Connection`; `Krylov` for the vector w; `RationalReconstruction.div`. Cost: KrylovPrefix 7.7 s / 1.0 GB.
- Not written: `Matrix.Evaluation` bridge (ev p ∙ v = apply p v); P5 still parked (needs gcd/coprime lemmas: plan above in "P0.3 continuation").
- No `BACKLOG.md` exists in the repository; the backlog used was the P0–P5 chain in this session. LeanSig/Sumcheck tasks are not in any file visible to this session.

## Root bounds and multiplicities over rings (this round; see BACKLOG.md)

All checked with patched Agda 2.10.0; commits on `tmp` (see `git log`).
- `Algebra.UnitRoots` (+Example, 3 s): nonzero polynomial of degree ≤ d has ≤ d roots at unit-separated nodes, any commutative ring, explicit inverses as data. Independent adaptation of the domain proof (Lidl–Niederreiter Thm 1.66). Assumptions actually weakened: no zero-divisor hypothesis, no residue-field map; only f ≠ 0 (coefficients), so it covers f ≡ 0 mod p, which `ReductionRootBound` does not. Not weakened: nodes must be unit-separated (counterexamples 2X over ℤ/4, X²−1 over ℤ/8).
- `Algebra.UnitSeparatedRoots` (+Example): Schwartz–Zippel (per-variable degree) on unit-separated grids over any commutative ring, by instantiating `SchwartzZippel.FromRoots` (whose header already anticipated this module name).
- `Algebra.SchwartzZippel.TotalDegree`: `total-degree`: s·#zeros ≤ D·s^k for f ≠ 0 with `TD f D` (coefficient i has total degree ≤ D − i). Generic in `Sep`/`bound`, so it covers domains and unit-separated rings. Counting only. Bridge for later work (not built): Sumcheck round polynomials of degree ≤ d in each of k variables have total degree ≤ k·d, so the per-variable bound is the special case D = k·d; batch/PIT use the D/s form directly with s = |S| (probability = counting divided by s^k, via `Probability.Rational.uniform`). Unequal set sizes not done (the induction would carry s_i per variable).
- `Algebra.Polynomial.Coprime`: `Cop`, `lin-cop`, `pow-cop` (Bézout for (X−a)^m, (X−b)^n when b−a is a unit), `coprime-divides`, `product-divides`, `crt` (explicit solution of x ≡ r mod p, x ≡ s mod q) and `crt-unique`. Independent derivation; Bézout/CRT for comaximal ideals is standard (Atiyah–Macdonald Prop. 1.10, 1.11).
- `Algebra.Polynomial.MultiplicityBound`: Σ mᵢ ≤ deg f at unit-separated points over rings with 1 ≠ 0 (monic factors, `degree-monic`). Domain/distinct-points version already existed (`Roots.Domain.multiplicity-bound`).
- Comparison with the residual-field approach: unit-separated ⇔ distinct residues in a local ring with residue field; the new bound drops the need for φ(f) ≠ 0.
- Not done / parked: multivariate Hasse derivatives and the grid multiplicity bound Σ mult ≤ D·s^(n−1) (needs a multivariate jet notion on `MPoly`; start from `Polynomial.Hasse` + `TD`); Hermite reconstruction from Hasse jets (CRT for two moduli is done; iterate for several nodes, then relate residues mod (X−a)^m to Hasse jets `Polynomial.Hasse`); LLL plumbing P1.2 (all lemmas exist; needs: integer prefix-potential D(B) = Π det Gram(first i rows), `size-step` ↦ unitriangular E (GramTransform), `swap-step` ↦ permutation + `potential-drop` + `GramPermute`, then a fuel bound from `PotentialBound.steps` and termination of `lll`; est. 300+ lines); P1.3 gaps not surveyed.
- `Coprime.crt-many`: explicit x with x ≡ rᵢ mod (X − aᵢ)^mᵢ at unit-separated nodes (existence half of modular Hermite interpolation, any commutative ring, no factorials). Missing for P1.1: uniqueness of the bounded-degree representative for several nodes (iterate `crt-unique` + monic degree bound `MultiplicityBound.degree-monic`), and the translation of "(X−a)^m ∣ x − r" into Hasse-jet equalities (`Polynomial.Hasse`).

## Common kernel of C ↦ (A·C, C·B) (2026-12-14, branch `minor-inverse`)

- `LinearAlgebra.KernelBasis` (4dd6d30): matrices `K` (generators) and `Coord`
  with `H·K = 0`, `Coord·K = I`, `K·Coord·x = x` on the kernel, derived from
  `Elimination.Solve` and `EncodeLinear.matrix`. `RankTranspose` now exports
  `dot-row`, `dot-col`, `dot-sym` (6b25c95).
- `LinearAlgebra.TensorKernel` (5a52fd9): `encode X = K_A X K_Tᵀ`,
  `decode C = S_A C S_Tᵀ` between ν(A) × ν(Bᵀ) matrices and the common
  kernel; both round trips proved. Checked with patched Agda 2.10.0
  (`-M8G`, about 6 s per module).
- No executable example: an attempted 𝔽₂ example with A = B = (1 1) did not
  typecheck because `νA` (private) did not reduce to the literal 1 in the
  expected type of `X`; unresolved.
- Remaining for the hypergraph-product dimension: (1) nullity of the stacked
  map C ↦ (A C, C B) equals ν(A)·ν(Bᵀ), by cardinality transport
  (`KernelCount.kernel-count` with the bijection above) or by
  `rank-kronecker` on K_A ⊗ K_T; (2) flattening of `Product.boundary₂/₁`
  to matrices via `Matrix.Kronecker` (`combine`/`remQuot` indexing) and
  agreement with the executable maps; (3) the transposed boundary D₁ᵀ and
  rank-nullity arithmetic; (4) the Boolean `Coding.Vector` code with checks
  D₁, D₂ᵀ and `Rank.Generic.rank≡elimination`.

## Hypergraph-product dimension, generic part (2026-12-14, branch `minor-inverse`)

- `LinearAlgebra.KernelDimension.kernel-nullity`: if H·E = 0, D·E = I_r and
  E·D·x = x on ker H, then nullity H = r (L = S·E and R = D·K inverse; rank
  monotonicity; no counting).
- `LinearAlgebra.TensorKernelNullity.nullity-stacked`: for the stacked map
  [I_p ⊗ A ; Bᵀ ⊗ I_n] on column-vectorized C, nullity = ν(Bᵀ)·ν(A). Uses
  `Matrix.KroneckerVec.kronecker-mulVec-vec` (Roth) and `TensorKernel`.
  `nullity-swap`: block order does not matter.
- `LinearAlgebra.HypergraphDimension`: ∂₂, ∂₁, rank-∂₂, rank-∂₁,
  `hypergraph-dimension`, `dimension-∸` (arithmetic with truncated subtraction).
- Check (patched Agda 2.10.0, -M8G): each module 6-8 s. An example for
  `TensorKernel` is still missing (see above).
- Consumer: agda-qec `Coding.HypergraphProduct.Dimension`.
