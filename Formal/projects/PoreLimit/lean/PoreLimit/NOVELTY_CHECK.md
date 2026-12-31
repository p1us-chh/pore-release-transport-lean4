# Prior-Art & Novelty Gate Report: `PoreLimit`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Theoretical Physics / free-boundary optimization
- **Date Checked**: 2026-12-29

## 1. Cross-Disciplinary Synonyms & Search Queries

The finite-path problem has two uniformly and independently sampled vertices (start and target) and a fixed total reversible holding capacity. We look for **every** threshold at which the support of its variance minimizer expands, a sharp length-independent localization bound and the first correction to each load and threshold at large length. This continues PorePath. We checked optimal traps, dwell-time allocation, chemical residence times, reversible adsorption, clock precision, waiting times, hitting-time variance, mean passage and Kemeny optimization, path Laplacians, screened Green functions and discrete biharmonic obstacle problems. Web searches combined holding times with first-passage optimization, stationary targets, path-graph variance and fixed waiting resources, and also combined free boundaries, mass constraints and discrete biharmonic obstacles.

## 2. Literature, Preprint & Repository Findings (`arxiv` + `zenodo` + Web Search)

The repository probes used 13 arXiv conjunctions (including optimal diffusivity, binding, quenched traps, trapping in a chain, variable transit cost, obstacles and Kemeny variance) and seven Zenodo conjunctions (residence time with pore and variance, quenched trap with first passage, random walks with optimal diffusivity, biharmonic obstacles, and related queries). Matches included optimal search, a Bernoulli problem and a record on entropy first-passage bounds in Markov rings. Their objectives or stochastic models differ.

The related [Akimoto and Saito preprint](https://arxiv.org/abs/1901.00624) analyzes biased quenched traps and long-period first-passage statistics. [Doyle](https://arxiv.org/abs/0909.2636) discusses Kemeny's constant, a different random-target first moment. [Biharmonic free boundary regularity](https://arxiv.org/abs/1603.06819) concerns a continuum obstacle problem. None was found to give the finite path thresholds or the first correction to this central support law. In particular, fixing the *total* load while the order grows is essential.

### Shared literature boundary

- Deng, Chang and Yang [arXiv:2605.24479](https://arxiv.org/abs/2605.24479) treat a single weighted chord on a possibly heterogeneous cycle. Their Pareto design question, resistance updates and convergence-rate motivation are prior work.
- Pérez Álvaro and Shen [arXiv:2612.13631v1](https://arxiv.org/abs/2612.13631) treat unweighted edge addition. Section 7 gives an exact result for two edges when four divides n and another for three when six divides n. Their shifted cycle Green function and two-contact Schur test are direct precedents. We use the preprint citation since we did not establish a journal issue.
- Bhoite, Dhuli, Werner and Kansanen [arXiv:2609.29790](https://arxiv.org/abs/2609.29790) study budgeted Kirchhoff-index augmentation by a semidefinite relaxation, rounding and greedy designs for general graphs.
- Le, van der Burg, Heidergott, Lindner and Zocca [arXiv:2603.26414v2](https://arxiv.org/abs/2603.26414) derive first-passage cost moments and gradients in Markov renewal models with random traversal costs. General moment identities and variance optimization already have prior art.
- Chen and Yang, [Ars Combinatoria 127 (2016), 315–328](https://dblp1.uni-trier.de/db/journals/arscom/arscom127.html), address the smallest Kirchhoff indices among unweighted tricyclic graphs. They do not pose a variable-strength spectral-gap maximization problem on a fixed cycle.

A negative search is not a priority proof. Public sources and previous manuscripts may use other formulations. We claim no resolution of a named open problem and no independent priority for the analytic tools. Automated access to the main Erdős site returned 403. A read-only search used the [public mirror](https://github.com/0bserver07/erdos-navigator), with 1,217 records and incomplete late entries. The three additional code search corpora were [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems). All searches here have limited coverage.

Only Le et al. address the traversal-time optimization family directly. Their general moment and design methods do not appear to supply the sorted activation law for reversible vertex binding. The remaining four papers optimize or analyze edges.

## 3. OEIS & Small-n Numerical Fingerprint (`novelty_probe.py oeis`)

Exact rational solves gave these fingerprints for activation of the second layer, starting at path order 5:
- numerators 5,2,2037,35,537219,58130,22029073,507514904,3757309933
- denominators 17,3,1847,22,253219,21629,6709407,129993719,826430705

Activation of a five-site interval starting at order 7 with increment two gave:
- numerators 2037,4977,3443,6383,10895,17459,79857,116949,55223
- denominators 1847,4981,3653,7039,12349,20199,93871,139229,66429

These four sequences, their termwise decrements and first differences returned JSON null (confirmed after the script's null parsing failure). The positive support size at total capacity 17/8 for orders 3,5,...,23 starts 3,5,5,7,7,7,7,7,7,7,7. It also gave null. Its decrement matches a segment of A071809 (squarefreeness), and first differences hit several short zero-rich segments such as A000086 (a quadratic congruence) and A355432 (divisors). No match explained the weighted design or thresholds.

## 4. Mathlib & Formal Conjectures Check (`novelty_probe.py mathlib`)

Mathlib searches for firstPassage, hittingTime, quenchedTrap, Kemeny, residenceTime, adsorption, biharmonic, freeBoundary, tridiagonal, pathGraph, capacityAllocation and related terms returned path or general stopping-time machinery. Queries across the three code repositories for adsorption, first passage, hitting time, Kemeny, residence time, free boundary, biharmonic, screened Poisson, traversal costs and capacity allocation did not identify the law. The Erdős mirror checks cover first passage, exit and holding times, hitting time, sorption and biharmonic.

## 5. Final Novelty Verdict

OPEN_REFINEMENT of the finite free-boundary construction. No exact prior result located for the combined global thresholds, support bound and first-order localization law. We claim no novelty for the use of a continued fraction, a differentiation rule for rational profiles, or the underlying moment identities. The intended claim concerns this path model with dimensionless loads. It is not a law for fixed surface outlets or an empirical materials result.
