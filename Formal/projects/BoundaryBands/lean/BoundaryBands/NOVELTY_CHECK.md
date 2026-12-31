# Prior-Art & Novelty Gate Report: `BoundaryBands`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Pure Math / parametric optimization, with an application to Theoretical Physics
- **Date Checked**: 2026-12-29

## 1. Cross-Disciplinary Synonyms & Search Queries

An ordered design with fixed total and fixed first moment has a mean-variance portfolio analogue. We searched the critical line algorithm, support changes along the efficient frontier, structured and tridiagonal inverse covariances, Markowitz models with nonnegative weights, convex order and mean-preserving spreads, Green matrices, discrete convexity with moment constraints, Monge resource allocation, single crossing in comparative statics, and first-passage minimization in chains. Web queries included "contiguous support" + parametric quadratic programming, monotone active sets, critical line + structured covariance, no short sales + Markowitz + tridiagonal, and Green matrices + total positivity. The ordered slopes in the target are *marginal cost slopes in the moment coordinate*, an important distinction from convexity of the objective in the allocation.

## 2. Literature, Preprint & Repository Findings (`arxiv` + `zenodo` + Web Search)

The repository probes ran 13 arXiv queries covering these synonyms and 6 Zenodo queries, including efficient frontier / parametric quadratic programming, Markowitz / critical line / algorithm, and minimizing variance / hitting time. The strict conjunctions leave limited coverage. The trap-model hits include [Akimoto and Saito](https://arxiv.org/abs/1901.00624). They treat first-passage statistics of a biased revolution with sample disorder. The archive [cvxcla](https://zenodo.org/records/25574238) implements critical-line optimization. Other hits on birth-death updating concern evolutionary graph theory or matrix powers.

[Markowitz (1956)](https://onlinelibrary.wiley.com/doi/10.1002/nav.3800030110) addresses linearly constrained quadratic optimization. [Sharpe's account](https://web.stanford.edu/~wfsharpe/mia/opt/mia_opt3.htm) explains changing active constraints on the critical line. Piecewise-affine solutions of multiparametric quadratic programs are classical, e.g. [Bemporad, Morari, Dua and Pistikopoulos](https://www.sciencedirect.com/science/article/abs/pii/S0005109801001741). Ordinary barycentric exchanges, Jensen inequalities and interpolation are not new. Those sources do not by themselves imply a contiguous active interval, single crossing of any two optima, or a sharp per-site capacity for a straddling optimum.

### Shared literature boundary

- Deng, Chang and Yang [arXiv:2605.24479](https://arxiv.org/abs/2605.24479) treat a single weighted chord on a possibly heterogeneous cycle. Their Pareto design question, resistance updates and convergence-rate motivation are prior work.
- Pérez Álvaro and Shen [arXiv:2612.13631v1](https://arxiv.org/abs/2612.13631) treat unweighted edge addition. Section 7 gives an exact result for two edges when four divides n and another for three when six divides n. Their shifted cycle Green function and two-contact Schur test are direct precedents. We use the preprint citation since we did not establish a journal issue.
- Bhoite, Dhuli, Werner and Kansanen [arXiv:2609.29790](https://arxiv.org/abs/2609.29790) study budgeted Kirchhoff-index augmentation by a semidefinite relaxation, rounding and greedy designs for general graphs.
- Le, van der Burg, Heidergott, Lindner and Zocca [arXiv:2603.26414v2](https://arxiv.org/abs/2603.26414) derive first-passage cost moments and gradients in Markov renewal models with random traversal costs. General moment identities and variance optimization already have prior art.
- Chen and Yang, [Ars Combinatoria 127 (2016), 315–328](https://dblp1.uni-trier.de/db/journals/arscom/arscom127.html), address the smallest Kirchhoff indices among unweighted tricyclic graphs. They do not pose a variable-strength spectral-gap maximization problem on a fixed cycle.

A negative search is not a priority proof. Public sources and previous manuscripts may use other formulations. We claim no resolution of a named open problem and no independent priority for the analytic tools. Automated access to the main Erdős site returned 403. A read-only search used the [public mirror](https://github.com/0bserver07/erdos-navigator), with 1,217 records and incomplete late entries. The three additional code search corpora were [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems). All searches here have limited coverage.

The present question arises from minimizing a holding-time variance at a prescribed mean. Le et al. are related through first-passage optimization. The four edge-design sources do not study the sign and support of an optimizer with these two moment constraints. The grounding and its physical interpretation are treated separately. This module isolates the ordered optimization principle.

## 3. OEIS & Small-n Numerical Fingerprint (`novelty_probe.py oeis`)

The exact single-outlet chain with one unit of total storage, including the outlet, gave the following sequences starting at n=3. Number of nontrivial affine intervals along the target-mean axis through n=25:
2,4,5,7,8,10,11,13,14,16,18,19,21,22,24,25,27,28,30,31,33,35,36.
Maximum number of positive layers:
2,3,3,3,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8.
Reduced denominator of the first capacity threshold through n=15:
2,8,16,26,38,52,68,86,106,128,152,178,206.
Each string and its decrements and first differences were queried. The first two tests were repeated at longer length after multiple short hits. A near match with the Beatty sequence A329847 disappears after extension. A059559 and A286323 persist as short-string matches on decremented counts. A163563 is a self-describing repetition sequence. A082111 and A005843 reflect elementary quadratic and linear expressions in the threshold denominator. No hit reviewed supplied an optimization theorem. We make no conjecture that any of these finite coincidences persists. Empty outputs of the null-parsing branch were checked separately against the JSON endpoint.

## 4. Mathlib & Formal Conjectures Check (`novelty_probe.py mathlib`)

The local Mathlib queries covered Markowitz, convexOrder, meanPreserv, majorization, mongeMatrix, singleCrossing, isotonic, efficientFrontier, portfolio, quadraticProgram, criticalLine, KuhnTucker, firstPassage, slope lemmas, barycentric coordinates and tridiagonal matrices. Hits include general convex slopes and convex combinations. Queries in formal-conjectures, Physlib and the Erdős problem code repository included Markowitz, convexOrder, singleCrossing, meanVariance, quadraticProgramming, KuhnTucker and hittingTime. The Erdős mirror search covered first passage, hitting times and trapping terminology.

## 5. Final Novelty Verdict

OPEN_REFINEMENT. The proposed sufficient structural hypothesis is a positive baseline, a negative diagonal, and nonnegative dependence on strictly higher sites for each consecutive marginal slope jump. Under the exact first variation, the claim comprises interval support, a finite backward formula, uniqueness certified by single crossing, and the exact mass at which a given level can first lie strictly between two occupied ones. No identical result was located. This is a limited search, not a universal priority assertion.
