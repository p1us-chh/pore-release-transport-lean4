# Prior-Art & Novelty Gate Report: `PorePath`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Theoretical Physics / discrete optimization
- **Date Checked**: 2026-12-29

## 1. Cross-Disciplinary Synonyms & Search Queries

The object is one nonnegative vector of reversible holding capacities on a path, with fixed sum. The start and the single absorbing vertex are sampled uniformly and independently for each trial. The variance is taken over this combined experiment. We looked for optimal disorder, trapping-time allocation, diffusive search, reversible binding-site design, variance of random-target hitting times, quenched trap models, finite-chain Kemeny optimization, the discrete biharmonic obstacle problem and a screened path Green function. Web searches included the combinations "optimal distribution" + heterogeneous diffusion + binding, "first passage time variance" + rates + biochemical clocks, "biharmonic" + obstacle + path Laplacian and path graph + holding rates + random target. Web searches with MathOverflow / Scholar site filters were supplementary. They are not a full index search.

## 2. Literature, Preprint & Repository Findings (`arxiv` + `zenodo` + Web Search)

The repository script ran 12 strict arXiv searches, including mean first passage / variance / optimization / diffusion, trapping / optimization / mean first passage / chain, optimal diffusivity / first passage time, adsorption / first passage / residence time, Kemeny / path graph / optimization, and discrete biharmonic obstacles. Six Zenodo searches combined first passage with adsorption and desorption, trapping and optimization, variance and chain, residence time and pore, and also considered binding sites / diffusive transport and discrete biharmonic / obstacle. Records on stochastic modelling, path length and biological incubation did not provide this optimizer.

[Akimoto and Saito](https://arxiv.org/abs/1901.00624) calculate first-passage statistics for a biased revolution in quenched periodic traps, including a large-period description by sample moments. [Bauer and Nadler](https://pmc.ncbi.nlm.nih.gov/articles/PMC1513537/) analyze channel transport with interactions and blocking. [Geometry-controlled kinetics](https://www.nature.com/articles/nchem.622) and [classical fourth-order obstacle theory](https://numdam.org/item/ASNSP_1979_4_6_1_151_0/) are relevant. Optimization of first-passage statistics and inversion of tridiagonal matrices are established tools. The particular free boundary in a fourth-order *discrete* dual with a second-order screened active interval is the point to check here.

### Shared literature boundary

- Deng, Chang and Yang [arXiv:2605.24479](https://arxiv.org/abs/2605.24479) treat a single weighted chord on a possibly heterogeneous cycle. Their Pareto design question, resistance updates and convergence-rate motivation are prior work.
- Pérez Álvaro and Shen [arXiv:2612.13631v1](https://arxiv.org/abs/2612.13631) treat unweighted edge addition. Section 7 gives an exact result for two edges when four divides n and another for three when six divides n. Their shifted cycle Green function and two-contact Schur test are direct precedents. We use the preprint citation since we did not establish a journal issue.
- Bhoite, Dhuli, Werner and Kansanen [arXiv:2609.29790](https://arxiv.org/abs/2609.29790) study budgeted Kirchhoff-index augmentation by a semidefinite relaxation, rounding and greedy designs for general graphs.
- Le, van der Burg, Heidergott, Lindner and Zocca [arXiv:2603.26414v2](https://arxiv.org/abs/2603.26414) derive first-passage cost moments and gradients in Markov renewal models with random traversal costs. General moment identities and variance optimization already have prior art.
- Chen and Yang, [Ars Combinatoria 127 (2016), 315–328](https://dblp1.uni-trier.de/db/journals/arscom/arscom127.html), address the smallest Kirchhoff indices among unweighted tricyclic graphs. They do not pose a variable-strength spectral-gap maximization problem on a fixed cycle.

A negative search is not a priority proof. Public sources and previous manuscripts may use other formulations. We claim no resolution of a named open problem and no independent priority for the analytic tools. Automated access to the main Erdős site returned 403. A read-only search used the [public mirror](https://github.com/0bserver07/erdos-navigator), with 1,217 records and incomplete late entries. The three additional code search corpora were [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems). All searches here have limited coverage.

Of the five comparators, the March paper is the closest in objective. Its gradients do not supply this closed solution on the capacity simplex. Cycle augmentation changes conductances, not the holding profile.

## 3. OEIS & Small-n Numerical Fingerprint (`novelty_probe.py oeis`)

An exact inversion of the restricted KKT matrices first showed that full support begins at budgets
1/3, 4/5, 215/159, 748/381, 17283/6605, 27096/8207, 2000143/498715,
23986360/5062053, 326574259/59579073 for orders 3 through 11.
The numerator and denominator sequences, their termwise decrements and their first differences all gave JSON null (HTTP 200, independently rechecked after null parsing). A second test uses the number of positive sites at total mass 1,
3,4,3,4,3,4,5,4,5,4,5,4,5,4,5,4, starting at n=3. It and the two transformations found short alternating coincidences, e.g. A257564 (a triangle), A283431 (Hermite roots), A076622 (a polynomial coefficient extremum) and A097807 (a Riordan array). None of those supplied the path problem or its transition budgets.

## 4. Mathlib & Formal Conjectures Check (`novelty_probe.py mathlib`)

Searches for pathGraph, firstPassage, hittingTime, residenceTime, absorptionTime, quenchedTrap, biharmonic, bilaplacian, tridiagonal, lapMatrix, screenedPoisson, obstacleProblem, Kemeny, adsorption and optimalTransport returned infrastructure on paths, graph Laplacians and stopping times. The three code-search repositories above were queried for firstPassage, absorbingTime, obstacleProblem, biharmonic, Kemeny and adsorption. The isolated crystal-components hit does not state this result. Searches of the Erdős mirror include first passage, exit time, holding time, hitting time, biharmonic and sorption.

## 5. Final Novelty Verdict

OPEN_REFINEMENT of PoreCriterion and earlier three-site work. No identical all-order, all-budget free-boundary formula was found. The intended refinement includes the actual Markov moment equations, a rational recursion for a candidate on an explicit central interval, a certificate valid beyond that interval and the critical mass for activation of both end vertices. No novelty is claimed for the KKT condition, the inverse of a path tridiagonal matrix, or any scalar special case alone.
