# Moved modules

Modules of agda-math at commit `555f999` that now live elsewhere. The last column lists the names that the new module does not have, with another module that has the name, if any. A missing name does not mean a missing theorem: the library may prove the same or a stronger statement under another name. The old text of a module is `git show 555f999:src/PATH.agda`.

| Module | Now in | New name | Names not in the new module, or note |
|---|---|---|---|
| `Algebra.FiniteField.Frobenius` (removed on 28 December 2026 as a duplicate; last present at `5abf03a`) | agda-linear-algebra | `LinearAlgebra.FiniteFieldFrobenius` | `frobenius` has the same statement |
| `Algebra.AbelSummation` | agda-linear-algebra | same |  |
| `Algebra.AbelSummationExample` | agda-linear-algebra | same |  |
| `Algebra.Alternating` | agda-linear-algebra | same |  |
| `Algebra.EuclideanGCD` | agda-polynomial-algebra | same |  |
| `Algebra.LagrangeIdentity` | agda-linear-algebra | same |  |
| `Algebra.LagrangeIdentityExample` | agda-linear-algebra | same |  |
| `Algebra.OrderedSums` | agda-linear-algebra | same |  |
| `Algebra.OrderedSumsExample` | agda-linear-algebra | same |  |
| `Algebra.Polynomial.Base` | agda-polynomial-algebra | same | `*-assoc` → `Polynomial.ListRing`, `*-comm` → `Polynomial.ListRing`, `*-cong` → `Polynomial.ListRing`, `*-congʳ` → `Polynomial.ListRing`, `*-congˡ` → `Polynomial.ListRing`, `*-cons` → `Polynomial.ListRing`, `*-const` → `Polynomial.ListRing`, `*-distribʳ` → `Polynomial.ListRing`, `*-distribˡ` → `Polynomial.ListRing`, `*-identityʳ` → `Polynomial.ListRing`, `*-identityˡ` → `Polynomial.ListRing`, `*-neg` → `Polynomial.ListRing`, `*-shift` → `Polynomial.ListRing`, `*-sub` → `Polynomial.ListRing`, `*-zeroʳ` → `Polynomial.ListRing`, `*-·` → `Polynomial.ListRing`, `+-assoc` → `Polynomial.Coefficients`, `+-comm` → `Polynomial.ListRing`, `+-cong` → `Polynomial.Coefficients`, `+-identityʳₚ` → `Polynomial.Coefficients`, `-ₚ-inverseʳ` → `Polynomial.ListRing`, `-ₚ-inverseˡ` → `Polynomial.ListRing`, `-ₚ_` → `Polynomial.ListRing`, `Poly` → `Polynomial.Multivariate`, `X` → several modules, `_*ₚ_` → `Polynomial.ListRing`, `_+ₚ_` → `Polynomial.Coefficients`, `_·_` → `Polynomial.ListRing`, `_∣_` → `Matrix.DivisibilityBudget`, `_≈ₚ_` → no such name, `coeff` → several modules, `coeff-*-cons` → `Polynomial.ListRing`, `coeff-neg` → `Polynomial.ListRing`, `coeff-tl` → `Polynomial.Coefficients`, `coeff-·` → `Polynomial.ListRing`, `cons-cong` → `Polynomial.Coefficients`, `const` → `Polynomial.ListRing`, `decompose` → `Freyd.ColumnImage`, `equation` → several modules, `eval` → several modules, `eval-*` → `Polynomial.ListRing`, `eval-+` → `Polynomial.ListRing`, `eval-cong` → `Polynomial.Vector`, `eval-const` → `Polynomial.ListRing`, `eval-neg` → `Polynomial.ListRing`, `eval-zero` → several modules, `eval-·` → `Polynomial.ListRing`, `go` → several modules, `hd` → `Algebra.SubmoduleLengthWitness`, `neg-cong` → `Freyd.SplitExact`, `neg-·` → `Polynomial.ListRing`, `polyRing` → `Polynomial.ListRing`, `quotient` → several modules, `rest` → several modules, `shift-*` → `Polynomial.ListRing`, `split` → several modules, `split-*` → no such name, `step` → several modules, `sub-self` → `Polynomial.ListRing`, `sub-zero` → `Freyd.ExtExact`, `tl` → `Matrix.Companion`, `zero-*` → `Polynomial.ListRing`, `·-*` → `Polynomial.ListRing`, `·-+` → `Polynomial.ListRing`, `·-cong` → `Polynomial.ListRing`, `·-·` → `Polynomial.ListRing`, `≈-head` → `Polynomial.Coefficients`, `≈-refl` → `Polynomial.Coefficients`, `≈-sym` → `LinearAlgebra.TensorKernel`, `≈-tail` → `Polynomial.Coefficients`, `≈-trans` → `LinearAlgebra.TensorKernel` |
| `Algebra.Polynomial.Congruence` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.Coprime` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.CoprimeExample` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.Degree` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.Euclid` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.EuclidExample` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.JetInterpolation` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.JetInterpolationExample` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.Leibniz` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.LeibnizExample` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.LinearRecurrence` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.MultiplicityBound` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.RationalReconstruction` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.RationalReconstructionExample` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.RecurrenceSynthesis` | agda-linear-algebra | same |  |
| `Algebra.Polynomial.RecurrenceSynthesisExample` | agda-linear-algebra | same |  |
| `Algebra.Polynomial.Roots` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.RootsExample` | agda-polynomial-algebra | same |  |
| `Algebra.Polynomial.Taylor` | agda-polynomial-algebra | same | `X-shift` → `Polynomial.ListRing`, `compose` → several modules, `compose-*` → `Polynomial.ListTaylor`, `compose-+` → `Polynomial.ListTaylor`, `compose-X` → `Polynomial.ListTaylor`, `compose-assoc` → `Polynomial.ListTaylor`, `compose-cong` → `Polynomial.Monic`, `compose-cong′` → `Polynomial.ListTaylor`, `compose-const` → `Polynomial.ListTaylor`, `compose-zero` → `Polynomial.ListTaylor`, `compose-·` → `Polynomial.ListTaylor`, `divides⇒jet` → `Polynomial.ListTaylor`, `expand` → several modules, `jet⇒divides` → `Polynomial.ListTaylor`, `plus` → several modules, `pow` → several modules, `powers` → `Polynomial.ListTaylor`, `taylor` → `Polynomial.Hasse`, `t≈` → `Polynomial.ListTaylor` |
| `Algebra.Polynomial.TaylorExample` | agda-polynomial-algebra | same |  |
| `Algebra.RangeSum` | agda-linear-algebra | same |  |
| `Algebra.RationalOrder` | agda-linear-algebra | same |  |
| `Algebra.SaturatedQuadratic` | agda-linear-algebra | same |  |
| `Algebra.SaturatedQuadraticExample` | agda-linear-algebra | same |  |
| `Bits.Xor` | agda-polynomial-algebra | same |  |
| `Certificate.IntervalSum` | agda-linear-algebra | same |  |
| `Certificate.IntervalSumExample` | agda-linear-algebra | same |  |
| `Codes.ReedMuller` | agda-coding-theory | same |  |
| `Combinatorics.AdaptiveDraws` | agda-combinatorics | same |  |
| `Combinatorics.BoundedComposition` | agda-combinatorics | same |  |
| `Combinatorics.BoundedCompositionParameters` | agda-hash-signatures | same |  |
| `Combinatorics.CompositionRank` | agda-combinatorics | same |  |
| `Combinatorics.IndependentDraws` | agda-combinatorics | same |  |
| `Combinatorics.InvolutionSum` | agda-linear-algebra | same |  |
| `Combinatorics.InvolutionSumExample` | agda-linear-algebra | same |  |
| `Combinatorics.MixedComposition` | agda-combinatorics | same |  |
| `Combinatorics.SymmetricChain` | agda-combinatorics | same |  |
| `Combinatorics.SymmetricChainProduct` | agda-combinatorics | same |  |
| `Counting.Blocks` | agda-combinatorics | same |  |
| `Counting.FinInjective` | agda-combinatorics | same |  |
| `Counting.Finite` | agda-linear-algebra | same |  |
| `Counting.FiniteBridge` | agda-linear-algebra | same |  |
| `Counting.FunctionCount` | agda-linear-algebra | same |  |
| `Counting.Parametrized` | agda-linear-algebra | same |  |
| `Counting.WeightedFinite` | agda-linear-algebra | same |  |
| `Encoding.Codec` | agda-combinatorics | same |  |
| `Integer.Bezout` | agda-linear-algebra | same |  |
| `Integer.Examples` | agda-linear-algebra | same |  |
| `Integer.Hermite` | agda-linear-algebra | same |  |
| `Integer.Kernel` | agda-linear-algebra | same |  |
| `Integer.Operations` | agda-linear-algebra | same |  |
| `Integer.Smith` | agda-linear-algebra | same | `interior` was a local step of a proof. |
| `KEM.Base` | agda-hqc | same |  |
| `KEM.Examples` | agda-hqc | same |  |
| `KEM.Failure` | agda-hqc | same |  |
| `KEM.Hybrid` | agda-hqc | same |  |
| `Lattice.GramDeterminantProduct` | agda-linear-algebra | same |  |
| `Lattice.GramExpansion` | agda-linear-algebra | same |  |
| `Lattice.GramSchmidt` | agda-linear-algebra | same |  |
| `Lattice.GramTransform` | agda-math | Lattice.GramCombination | Renamed because agda-linear-algebra has another theorem in `Lattice.GramTransform`. |
| `LinearAlgebra.AffineSolve` | agda-linear-algebra | same |  |
| `LinearAlgebra.AffineView` | agda-linear-algebra | same |  |
| `LinearAlgebra.ConditionalAffine` | agda-linear-algebra | same |  |
| `LinearAlgebra.ConditionalFibre` | agda-linear-algebra | same |  |
| `LinearAlgebra.Elimination` | agda-linear-algebra | same |  |
| `LinearAlgebra.EncodeLinear` | agda-linear-algebra | same |  |
| `LinearAlgebra.Factorization` | agda-linear-algebra | same |  |
| `LinearAlgebra.HypergraphDimension` | agda-linear-algebra | same |  |
| `LinearAlgebra.ImageCount` | agda-linear-algebra | same |  |
| `LinearAlgebra.KernelBasis` | agda-linear-algebra | same |  |
| `LinearAlgebra.KernelCount` | agda-linear-algebra | same |  |
| `LinearAlgebra.KernelDimension` | agda-linear-algebra | same |  |
| `LinearAlgebra.RankCertificate` | agda-linear-algebra | same |  |
| `LinearAlgebra.RankMinors` | agda-linear-algebra | same |  |
| `LinearAlgebra.RankMono` | agda-linear-algebra | same |  |
| `LinearAlgebra.RankTranspose` | agda-linear-algebra | same |  |
| `LinearAlgebra.ReducedEchelon` | agda-linear-algebra | same |  |
| `LinearAlgebra.ReducedEchelon.Existence` | agda-linear-algebra | same |  |
| `LinearAlgebra.ReducedEchelon.Shape` | agda-linear-algebra | same |  |
| `LinearAlgebra.SolutionCount` | agda-linear-algebra | same |  |
| `LinearAlgebra.TensorKernel` | agda-linear-algebra | same |  |
| `LinearAlgebra.TensorKernelNullity` | agda-linear-algebra | same |  |
| `LinearAlgebra.WideKernel` | agda-linear-algebra | same |  |
| `Matrix.Adjugate` | agda-linear-algebra | same |  |
| `Matrix.Block` | agda-linear-algebra | same | The column laws are the row laws on the transpose: `Matrix.Equivalence.transpose-op`. |
| `Matrix.CauchyBinet` | agda-linear-algebra | same | `box-zero′` was a local step of a proof. |
| `Matrix.CayleyHamilton` | agda-linear-algebra | same |  |
| `Matrix.CayleyHamiltonExample` | agda-linear-algebra | same |  |
| `Matrix.Corner` | agda-linear-algebra | same |  |
| `Matrix.Determinant` | agda-linear-algebra | same | `box-swap` → `Matrix.Determinant.Base`, `g` → several modules, `sum-box` → `Matrix.Determinant.Base`, `swap` → several modules, `weighted` → several modules, `weighted-alternating` → `Matrix.Determinant.Base`, `weighted-first` → `Matrix.Determinant.Base` |
| `Matrix.Determinant.Block` | agda-linear-algebra | same |  |
| `Matrix.Determinant.Hom` | agda-linear-algebra | same |  |
| `Matrix.Determinant.Sign` | agda-linear-algebra | same |  |
| `Matrix.Determinant.Transpose` | agda-linear-algebra | same |  |
| `Matrix.Determinant.Triangular` | agda-linear-algebra | same |  |
| `Matrix.DivisibilityBudget` | agda-linear-algebra | same |  |
| `Matrix.DivisibilityBudgetExample` | agda-linear-algebra | same |  |
| `Matrix.Equivalence` | agda-linear-algebra | same |  |
| `Matrix.Evaluation` | agda-linear-algebra | same |  |
| `Matrix.GramDeterminant` | agda-linear-algebra | same |  |
| `Matrix.GramDeterminantExample` | agda-linear-algebra | same |  |
| `Matrix.Hadamard` | agda-linear-algebra | same |  |
| `Matrix.HadamardExample` | agda-linear-algebra | same |  |
| `Matrix.HadamardField` | agda-linear-algebra | same |  |
| `Matrix.Kronecker` | agda-linear-algebra | same |  |
| `Matrix.KroneckerVec` | agda-linear-algebra | same |  |
| `Matrix.Krylov` | agda-linear-algebra | same |  |
| `Matrix.KrylovExample` | agda-linear-algebra | same |  |
| `Matrix.KrylovPrefix` | agda-linear-algebra | same |  |
| `Matrix.KrylovSequence` | agda-linear-algebra | same |  |
| `Matrix.KrylovSequenceExample` | agda-linear-algebra | same |  |
| `Matrix.Trace` | agda-linear-algebra | same | `trace-mul-comm` is `tr-cyclic`; `_⊖_`, `trace-sub`, `trace-commutator` are in `Matrix.TraceCommutator` of agda-math; `trace-mul-cycle` is `tr-rotate`. |
| `Matrix.UltrametricBound` | agda-linear-algebra | same |  |
| `Matrix.UltrametricBoundExample` | agda-linear-algebra | same |  |
| `NumberTheory.BalancedResidue` | agda-number-theory | same |  |
| `NumberTheory.KernelCount` | agda-number-theory | same |  |
| `NumberTheory.Valuation` | agda-number-theory | same |  |
| `Rational.SequentialCoupling` | agda-linear-algebra | same |  |
| `Ring.FiniteTable` | agda-polynomial-algebra | same |  |
| `Ring.IntegerSolver` | agda-linear-algebra | same | `int` → `Polynomial.IntegerSolver`, `int-*` → `Polynomial.IntegerSolver`, `int-+` → `Polynomial.IntegerSolver`, `morphism` → `Polynomial.IntegerSolver`, `nat` → `Polynomial.IntegerSolver` |
| `Ring.NaturalSolver` | agda-polynomial-algebra | same |  |
| `Ring.QuadraticOrder` | agda-polynomial-algebra | same |  |
| `Ring.QuadraticOrderExample` | agda-polynomial-algebra | same |  |
| `NumberTheory.FermatFour` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/FermatFour.agda` |
| `NumberTheory.FermatFive` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/FermatFive.agda` |
| `NumberTheory.FermatFiveReduction` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/FermatFiveReduction.agda` |
| `NumberTheory.FifthPowerResidues` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/FifthPowerResidues.agda` |
| `NumberTheory.GoldenFifthPower` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/GoldenFifthPower.agda` |
| `NumberTheory.GoldenFifthPowerIdentities` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/GoldenFifthPowerIdentities.agda` |
| `NumberTheory.GoldenDescent` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/GoldenDescent.agda` |
| `NumberTheory.GoldenDescentLemmas` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/GoldenDescentLemmas.agda` |
| `NumberTheory.FirstAdmissibleIdentities` | agda-fermat | same | old text: `git show ab93bb4:src/NumberTheory/FirstAdmissibleIdentities.agda` |
| `NumberTheory.PowerDivides` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/PowerDivides.agda` |
| `NumberTheory.CoprimeSquare` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/CoprimeSquare.agda` |
| `NumberTheory.PythagoreanTriple` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/PythagoreanTriple.agda` |
| `NumberTheory.PythagoreanTripleExample` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/PythagoreanTripleExample.agda` |
| `NumberTheory.GaussianDivision` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/GaussianDivision.agda` |
| `NumberTheory.GaussianDivisionExample` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/GaussianDivisionExample.agda` |
| `NumberTheory.GaussianGCD` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/GaussianGCD.agda` |
| `NumberTheory.GaussianGCDExample` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/GaussianGCDExample.agda` |
| `NumberTheory.EisensteinDivision` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/EisensteinDivision.agda` |
| `NumberTheory.EisensteinDivisionExample` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/EisensteinDivisionExample.agda` |
| `NumberTheory.EisensteinGCD` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/EisensteinGCD.agda` |
| `NumberTheory.EisensteinGCDExample` | agda-linear-algebra | same | old text: `git show ab93bb4:src/NumberTheory/EisensteinGCDExample.agda` |
| `Ring.QuadraticExtension` | agda-linear-algebra | same | old text: `git show ab93bb4:src/Ring/QuadraticExtension.agda` |
| `Ring.QuadraticExtensionExample` | agda-linear-algebra | same | old text: `git show ab93bb4:src/Ring/QuadraticExtensionExample.agda` |
| `Matrix.WalksExample` (`IsPreorder`, `enriched⇒preorder`, `preorder⇒enriched`) | agda-math | `Matrix.Preorder` | same names |
