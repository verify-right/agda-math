# Quest 31 handoff: initial investigation

Status: incomplete. No new Agda theorem, algorithm, executable example, or correctness claim has been produced. In particular, certified Hermite normal form, rational Gram–Schmidt, duality, multiplication matrices, conjugation, trace bounds, and idempotent decompositions remain open here.

## Existing foundations

- `agda-polynomial-algebra/src/Polynomial/Negacyclic.agda` defines negacyclic multiplication and proves multiplicativity of evaluation at a root. `Polynomial/CRT.agda` uses interpolation to recover coefficients and prove agreement with multiplication. See its `docs/002_negacyclic-crt.md` for assumptions and theorem names. These are integration points for a multiplication-matrix interpretation; they do not themselves establish the requested transpose or trace identities.
- `agda-number-theory/src/Finite` contains finite injection and permutation results; assess these before proving matrix reindexing lemmas.
- The standard library provides functional vectors (`Data.Vec.Functional`) and algebraic structures and morphisms (`Algebra.Morphism`). A matrix represented by two finite indices can use these interfaces; no matrix representation has yet been selected.
- Anthropic's `lattices/PaperDefs/Common/Lattices.lean` defines lattices through integer submodules and imports Mathlib's real inner-product, Gram matrix and dual-lattice libraries. Its assumptions and use of noncomputable definitions must be checked theorem by theorem before relating them to an executable rational construction.

## Reuse map and limitations

Negacyclic multiplication and its evaluation correspondence are relevant to PQC and FHE polynomial rings. Finite-index matrix and module interfaces could also support QEC linear maps, MPC linear operations, ZK linear constraints and spectral-repair calculations, but no integration or correctness for those applications has been demonstrated. A useful next result is a multiplication-matrix interpretation of the existing negacyclic product, followed by its transpose correspondence; this should reuse the existing coefficient operation rather than introduce a second product.

## Revisions and verification

- Target base: `agda-math` commit `4591627`; no new commit. Its library file already had an uncommitted name correction on inspection and was left untouched.
- Inspected local revisions: Anthropic formal-math `487d55985d80f85f6b749248c513ec43eae38336`, mathlib4 `3f9fb08b1b67ced646dadf7cf202a43ad5d715a8`, agda-polynomial-algebra `d48459fda9f42b2683e84b430203ee1c071f0baf`, agda-number-theory `3adf6272146f6f68f26876116d3d721624bf8199`, standard library `ac7c79b24ecf16cf82decc872d2690c2ee9d8498`. These are inspection records, not pinned dependencies or claims of remote availability.
- Agda 2.9.0 is installed. No type-check was run for this investigation because it adds no Agda module. No cryptographic security claim follows from the cited algebraic results.

## Quest 31.2 progress

`Negacyclic.Matrix.correct` proves coefficientwise agreement of matrix-vector application with existing negacyclic multiplication, for arbitrary vector length and commutative ring, modulo the ring equivalence. `Negacyclic.Examples` checks an integer instance by computation. Both type-check with Agda 2.9.0, `--safe --without-K`. The transpose correspondence is stated as a conjectural next result in the README and remains unproved. The construction reuses the existing convolution rather than defining a new polynomial product.

## Quest 31.3 progress

Branch base `86750299359c87e424feba4b004ffa0f925dbcc0`. `Negacyclic.Gram.gram-symmetric` proves symmetry of the column Gram matrix over the existing commutative-ring interface; an integer example computes a diagonal entry. Both modules type-check with Agda 2.9.0 and `--safe --without-K`. This is a specialization of the usual symmetry of a Gram matrix, not a proof of the remaining Gram identities.

Mathlib's `Matrix.transpose_circulant` and `Matrix.Fin.circulant_injective` use cyclic index subtraction. OpenAI/math `OAI.CirculantHadamard.rowCirculant_gram_apply` relates a cyclic Gram entry to autocorrelation using translation on `Fin n`; its proof is a related cyclic result, not a direct proof for the signed negacyclic wrap. Its finite Fourier developments include separate noncomputable constructions with stronger assumptions. Inspected revisions: Mathlib `3f9fb08b1b67ced646dadf7cf202a43ad5d715a8`; OpenAI/math `3344da59991ed94f9ba711217b29c1d760badfa6`.

The transpose correspondence needs a constructive equivalence between the existing bounded-subtraction matrix entries and signed modular reversal, including the zero-length case. Multiplication-matrix homomorphism, injectivity, autocorrelation, trace, duality, spectral decomposition, Gram–Schmidt and Hermite normal form remain unproved. No security conclusion follows.

## Quest 31.4 progress

Commit `d2f2190` proves `Negacyclic.Faithful.first-column` and `injective`: for each positive length, matrix column zero recovers the coefficient vector; pointwise ring-equivalent matrices therefore imply coefficientwise ring-equivalent vectors for every length. The proof uses `Data.Fin.Properties.toℕ<n` and standard Boolean bound reflection; the example computes and proves a concrete column entry. Agda 2.9.0 checked both the theorem and example with `--safe --without-K`. This is a constructive counterpart of Mathlib's [`Matrix.Fin.circulant_injective`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Circulant.html#Matrix.Fin.circulant_injective), for signed negacyclic rather than cyclic multiplication. No homomorphism or security result follows.

The transpose correspondence still needs a finite-index reversal and a proof that the two Boolean-guarded natural subtraction expressions in `matrix` produce corresponding opposite-signed wrapped coefficients. OpenAI's `rowCirculant_gram_apply` instead reindexes a cyclic sum by translation; it does not discharge those signed bounds. A search of the local standard library found no general Gram symmetry theorem for these function-indexed matrices; the existing proof uses its general `sum-cong-≋` and scalar commutativity. Matrix homomorphism, signed autocorrelation, trace, norm and involution compatibility remain open.

## Quest 31.5 progress

Branch `quest-31-5-constructive` starts at `01ff04d`. `Negacyclic.Involution` defines signed reversal with `Data.Fin.opposite`; `conjugate-involutive`, `conjugate-cong`, and `conjugate-injective` prove its involution and compatibility with coefficientwise ring equality. The definition handles zero and positive lengths and uses no coefficient normalizer. `Negacyclic.Examples.conjugate-example` evaluates a four-coefficient integer example. These are constructive coefficient identities, not yet a proof that substitution preserves multiplication or corresponds to matrix transpose.

Verification: Agda 2.9.0 completed with exit code 0 on `Negacyclic.Involution` and `Negacyclic.Examples`, using `--safe --without-K`. Commits `67e2b2a` and `dd48aff` were made before their Agda processes finished and do not independently type-check; `7192b75` fixes the proof. Preserve those commits and use the fixed tip. This violates the requirement that every commit type-check.

Next: prove entrywise that transposing `matrix b` equals `matrix (conjugate b)`. Split the finite-index comparison into nonwrapping and wrapping cases; connect `opposite-prop` to the Boolean bounds in `entry` and use `lookup∘tabulate`. Then prove the ring operations' compatibility with the matrix representation and derive Gram/trace identities. The remaining phases and integration points are unchanged from the earlier handoff. No cryptographic security claim is made.
