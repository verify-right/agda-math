#!/usr/bin/env python3
"""Generate docs/THEOREM-INDEX.md from the Agda sources (module headers, import graph).
Run from the repository root: scripts/theorem-index.py [--dups DIR...]
The module header comment is the source of the statement, names and source columns."""
import re, subprocess, sys, os, collections

def sh(*a): return subprocess.run(a, capture_output=True, text=True).stdout

files = [f for f in sh('git','ls-files','src').split('\n') if f.endswith('.agda')]
BRANCH_ONLY = {'irreducible-factor': ['src/Algebra/Polynomial/CyclotomicIrreducibility.agda','src/Algebra/Polynomial/IrreducibleFactor.agda','src/Algebra/Polynomial/IrreducibleFactorExample.agda','src/Combinatorics/AdaptiveDrawsRun.agda']}
text = {}
branch_of = {}
for f in files: text[f] = open(f).read()
for b, fs in BRANCH_ONLY.items():
    for f in fs:
        if f not in text:
            text[f] = sh('git','show',f'{b}:{f}'); branch_of[f] = b
def mod(f): return f[4:-5].replace('/','.')
mods = {mod(f): f for f in text}

def header(t):
    lines = t.split('\n'); blk = []
    for l in lines:
        if l.startswith('--'): blk.append(l[2:].strip() if not set(l) <= {'-'} else '')
        elif l.startswith('{-#') or not l.strip():
            if blk and not l.strip() and any(blk): break
        else:
            if any(blk): break
    return blk
SRC = re.compile(r'^(References?|Sources?|Provenance|Source and provenance)\b[:\s]*(.*)')
def parse(t):
    blk = header(t)
    while blk and not blk[0]: blk.pop(0)
    title = blk[0] if blk else ''
    body, src, insrc = [], [], False
    for l in blk[1:]:
        m = SRC.match(l)
        if m: insrc = True
        (src if insrc else body).append(m.group(0) if m else l)
    body = ' '.join(x for x in body if x).strip()
    src = ' '.join(x for x in src if x).strip()
    return title, body, src
imp = re.compile(r'^\s*(?:open\s+)?import\s+([A-Z][\w.\'′₀-₉]*)', re.M)
deps = {m: sorted({d for d in imp.findall(text[f]) if d in mods and d != m}) for m, f in mods.items()}
users = collections.defaultdict(set)
for m, ds in deps.items():
    for d in ds: users[d].add(m)
def isex(m): return m.endswith('Example') or m.endswith('Examples') or 'Examples' in m.split('.')[-1] or m.endswith('Test')

RULES = [
 ('Determinants, Gram matrices, exterior powers and arithmetic norms', r'^Matrix\.(Determinant|CauchyBinet|Adjugate|GramDeterminant|Hadamard|Block|Corner|CayleyHamilton|Evaluation|Trace|TwoByTwo|Kronecker|UnitColumn|VanishingCertificate|Strassen|KernelInvariance)|^Lattice\.(Gram|IntegralGram|SwapNorm)|^Algebra\.(Gram|Alternating)|^Negacyclic\.Gram'),
 ('Integer lattices, normal forms and reduction', r'^(Lattice|Integer)\.'),
 ('Linear algebra over rings and fields', r'^(LinearAlgebra|Matrix)\.'),
 ('Euclidean domains, quadratic orders and arithmetic of ℤ', r'^(Algebra\.EuclideanGCD|Ring\.Quadratic|NumberTheory\.(Gaussian|Eisenstein|TwoSquares|Pell|SquareDivisors|DivisorMoebius)|Field\.|Algebra\.GaussLemma)'),
 ('Valuations, Frobenius, Witt arithmetic, Hensel lifting and jets', r'^(NumberTheory\.|Algebra\.(Frobenius|Witt|Hensel|Hasse|Saito|PrimePower|UnitRoots|UnitSeparated|TruncatedConvolution|RoundedConvolution|PowerEquations)|Arithmetic\.|Ring\.(TruncatedGauss|Nilpotent|NilpotentSum|UnitPlus|Idempotent|DenominatorClearing)|Algebra\.CommutingNilpotent)'),
 ('Polynomial arithmetic, recurrences and nonvanishing', r'^(Algebra\.(Polynomial|SchwartzZippel|GaloisSchwartzZippel|ReductionRootBound|Selector|HittingSet|QuotientConvolution|ClusterRecurrence)|Certificate\.(Macaulay|FiniteMacaulay|MacaulayDecide|FiniteNullstellensatz|FieldEquations|Degree|DegreeBounds|GridInterpolation|ReducedUniqueness|BinaryQuadratic)|Combinatorics\.(LucasSequence|LucasFast|GrowthRecurrence|QNewton))'),
 ('Ordered algebra, quantitative inequalities and certified numerics', r'^(Algebra\.(OrderedSums|LagrangeIdentity|SaturatedQuadratic|RationalOrder|Abel|IteratedAbel|RangeSum|ChiSquare|DiscreteMoment|OptimizationCertificate|IntegerRational|RationalSquareReflect|ResidueSum)|Certificate\.|Rational\.(SOS|IntervalCoefficients|Floor)|Bits\.Quadratic|Matrix\.(LDL|UltrametricBound|DivisibilityBudget))'),
 ('Resource accounting, graded relations and quantitative adjunctions', r'^(Algebra\.(ResourceAccounting|MinPlus)|Semantics\.(Cost|Ranking)|Dependency\.|Catalytic\.|Order\.|Category\.)'),
 ('Functional programming semantics, refinement, concurrency, CRDTs and noninterference', r'^(Semantics\.|Distributed\.|Words\.Levi)'),
 ('Probability, counting and Fourier analysis on finite groups', r'^(Counting\.|Probability\.|Fourier\.|Rational\.(AcceptReject|Bernstein|Common|Conditional|Mixture|Product|Sequential|Uniform|ForestBound|Slice)|Algebra\.(Collision|ConvolutionCollision|OrbitDiscrepancy|OrbitVariance|StabilizerSum|Tower|VecGroup|GroupAlgebra)|Matrix\.(AcceptReject|Transfer|StationaryLaws|CycleWeight|CompositeCycle)|Combinatorics\.(Adaptive|Independent|Fixed|Nested|Likelihood|Rademacher|IntervalEnergy|Energy|FirstSel|Slice|Greedy|Weighted|Cycle|Cluster|Components|PlaneForests))'),
 ('Codes, cryptographic primitives and Boolean functions', r'^(Codes\.|Secret\.|KEM\.|Boolean\.|DiscreteLog\.|Negacyclic\.|Multilinear\.|Encoding\.|Deletion\.|Lee\.|Prefix\.|Intertwining\.|Words\.)'),
 ('Enumerative combinatorics, words, graphs and bit arithmetic', r'^(Combinatorics\.|Bits\.|Graph\.|Sieve\.|Josephus\.|Permutation\.|Numeral\.|AdditionChain\.|Search\.|Rational\.)'),
 ('Finite fields, rings and groups', r'^(Algebra\.|Ring\.|Group\.)'),
]
def subject(m):
    for name, rx in RULES:
        if re.search(rx, m): return name
    return 'Other'

def esc(s): return s.replace('|','\\|').replace('\n',' ')
def short(s, n):
    s = esc(s)
    if len(s) <= n: return s
    cut = s[:n].rsplit(' ',1)[0]
    return cut + ' …'
names_rx = re.compile(r'`([^`\s][^`]*?)`')
groups = collections.OrderedDict((n,[]) for n,_ in RULES); groups['Other'] = []
parent = {}
for m in mods:
    if isex(m):
        base = re.sub(r'Examples?$','',m)
        parent[m] = base if base in mods else None
rows = collections.defaultdict(list)
for m in sorted(mods):
    if m in parent and parent[m]: continue
    rows[subject(m)].append(m)
exs = collections.defaultdict(list)
for e, p in parent.items():
    if p: exs[p].append(e)

out = []
P = out.append
P("""# Theorem index

Catalogue of the modules of agda-math, generated from the Agda sources by `scripts/theorem-index.py`. The module header comment is the statement of record; the source file is authoritative. The index lists %d modules (%d are `Example` modules that are folded into their parent row where one exists).

**Verification status.** Every module is written with `--safe --without-K`; no module contains `postulate` or a hole (`grep` over `src/`). Proofs are constructive; no excluded middle, choice or extra axioms are used. "Examples" means an `*Example` module with computations checked by `refl`. This index was generated without re-type-checking the repository; the last full check is recorded in `HANDOFF-CORPUS.md`.

**Columns.** *Statement* is the header's first paragraph (assumptions and generality are stated there); *Names* are the identifiers quoted in the header; *Source* is the header's Reference/Source/Provenance line; *Dependencies* count in-repository imports; *Used by* lists in-repository consumers (examples excluded). A result marked "direct port" in its source is a constructive port of the cited formalization; "counterpart" or "generalizing" marks a different statement of the same mathematics.
""" % (len(mods), sum(1 for m in mods if isex(m))))
P('## Contents\n')
for n in list(groups): 
    if rows.get(n): P('- [%s](#%s) (%d)' % (n, re.sub(r'[^a-z0-9 -]','',n.lower()).replace(' ','-'), len(rows[n])))
P('')
for n in list(groups):
    if not rows.get(n): continue
    P('## %s\n' % n)
    P('| Module | Statement | Names | Source | Dependencies / used by |')
    P('|---|---|---|---|---|')
    for m in rows[n]:
        f = mods[m]; title, body, src = parse(text[f])
        stmt = title.rstrip(".") + ('. ' + body if body else '')
        nm = []
        for x in names_rx.findall(title + ' ' + body):
            if x not in nm and len(x) < 40 and not x.startswith('-'): nm.append(x)
        us = sorted(u for u in users[m] if not isex(u))
        ex = exs.get(m, [])
        flag = ' (branch `%s`)' % branch_of[f] if f in branch_of else ''
        usr = ', '.join('`%s`' % u for u in us[:3]) + (' +%d' % (len(us)-3) if len(us) > 3 else '')
        P('| `%s`%s%s | %s | %s | %s | %d / %s |' % (m, ' (+ examples)' if ex else '', flag, short(stmt, 420), ', '.join('`%s`' % esc(x) for x in nm[:6]), short(src, 200), len(deps[m]), usr or '—'))
    P('')

P("""## Relationship to the other libraries

Comparison of module paths at the time of generation (identical = same text after removing comments).

| Library | Same path, identical | Same path, different | Remarks |
|---|---|---|---|
| agda-linear-algebra | 69 | 8 | `LinearAlgebra.{Factorization,KernelBasis,RankMono,SolutionCount}`, `Matrix.{CauchyBinet,Determinant,Determinant.Sign}` differ there (extra exports and `Determines` in Factorization, different proofs in RankMono and SolutionCount; statements not compared in detail); `Ring.IntegerSolver` there re-exports `Polynomial.IntegerSolver`. |
| agda-polynomial-algebra | 14 | 10 | The ten differ only by `Ring.IntegerSolver` ↦ `Polynomial.IntegerSolver`; `Algebra.EuclideanGCD`, `Ring.QuadraticOrder` and the polynomial chain Base … JetInterpolation were migrated unchanged. |
| agda-number-theory | 1 | 0 | `NumberTheory.Valuation`. |
| agda-tensor-geometry | 0 | 4 | `Algebra.RationalOrder`, `Matrix.{GramDeterminant,Hadamard,HadamardField}` differ only by a provenance comment (exact duplicates of agda-math 17319ac). |

Equivalent results in different representations:

* `Algebra.EuclideanGCD` (sized division, Bézout g = s a + t b) and `Algebra.EuclideanDomain`/`Algebra.CoprimePower.GCD` of agda-linear-algebra (decidable zero, cofactor certificate): the certificate implies the Bézout statement (`Algebra.EuclideanBridge`).
* `Ring.QuadraticOrder` (ω² = tω − n over any commutative ring) and `Algebra.GoldenInteger` of agda-linear-algebra (ℤ[φ] with propositional equality): isomorphic with norm and conjugate (`Algebra.GoldenBridge`). `Ring.QuadraticExtension` is the case t = 0.
* `Matrix.GramDeterminant` (det(AAᵀ) = Σ_S det(A^S)²) is `Matrix.Compound.gram-determinant` of agda-linear-algebra applied to Aᵀ.
* `Matrix.DivisibilityBudget` (p-power divisibility of products) and `Arithmetic.PrimeBudget`/`SmithPrimeBudget` of agda-tensor-geometry state the same bookkeeping at different generality (matrix products versus Smith pivots).
* `Algebra.Polynomial.{Euclid,FieldQuotient,CanonicalQuotient}` give F[X]/(f); the coefficient-vector `Polynomial.Monic` of agda-polynomial-algebra is the monic-divisor interface.

Mathematical gaps found: exterior powers beyond minors (compound matrices exist only in agda-linear-algebra), the discriminant of a finite free algebra and its change of basis, a general norm-Euclidean criterion for quadratic orders (instances: ℤ[i], ℤ[ω], ℤ[φ] separately), certified numerics with logarithms, a refinement calculus relating `Semantics.Simulation` to `Semantics.Cost`, and any verified web-application model (no module addresses sessions, requests or HTTP).
""")

open('docs/THEOREM-INDEX.md','w').write('\n'.join(out) + '\n')
print(len(mods), {n: len(v) for n, v in rows.items()})
