# Prior-Art & Novelty Gate Report: `SurfacePath`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Theoretical Physics / transport, first passage and optimization
- **Date Checked**: 2026-12-29

## 1. Cross-Disciplinary Synonyms & Search Queries

A fixed collection of absorbing sites differs from sampling one target on each trial. We searched for killed Markov processes, occupation or Markov reward covariance until absorption, Kac moment formulas, optimal heterogeneous diffusion, passage-time precision at fixed mean, absorbing/reflecting birth-death chains, residence-time control, sticky boundaries, channel translocation, reversible binding, and two-sided surface escape. Web searches included "first passage time variance" + fixed mean + trapping, binding site location in nanopores, optimal rates in cellular timing, and optimal diffusivity with a reflecting and absorbing boundary. Critical-line, ordered design and convex-order searches are documented in the accompanying BoundaryBands report.

## 2. Literature, Preprint & Repository Findings (`arxiv` + `zenodo` + Web Search)

Thirteen arXiv probes covered first-passage variance / fixed mean, absorption time / birth death, occupation times / Kac / Green, adsorption and desorption, heterogeneous diffusion, nanopore residence, channel binding, trapping with reflection, and traversal costs. Seven strict Zenodo searches on these terms, including "Markov rewards" + variance and "reversible binding" + channel + translocation, each returned zero records. This does not exclude differently indexed prior work.

- [Fitzsimmons and Pitman (1999)](https://www.stat.berkeley.edu/~pitman/kac.pdf) develop Kac moment formulas for additive functionals. Moment expansions and positivity of covariance are background. [Aldous and Fill, Section 2.2](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch2.S2.html) discuss hitting and occupation identities.
- [Ghusinga and Singh](https://arxiv.org/abs/1510.00658) and [work on first-passage noise control](https://pmc.ncbi.nlm.nih.gov/articles/PMC5278449/) address timing precision under gene-expression dynamics. [Reva, DiGregorio and Grebenkov](https://arxiv.org/abs/2004.04510) analyze reversible binding in a signaling model. [Bauer and Nadler](https://pmc.ncbi.nlm.nih.gov/articles/PMC1513537/) study interactions and blocking in channel transport.
- A close 2026 result is [Menon, arXiv:2611.17470](https://arxiv.org/abs/2611.17470). It optimizes a spatial diffusivity under a volume-average constraint for the *mean* escape time in a reflecting-absorbing shell. Here the mobile motion is fixed. The controls are reversible holding capacities at vertices. Both the capacity sum and escape mean are prescribed, and the objective is the variance of escape from a uniform mobile start.

### Shared literature boundary

- Deng, Chang and Yang [arXiv:2605.24479](https://arxiv.org/abs/2605.24479) treat a single weighted chord on a possibly heterogeneous cycle. Their Pareto design question, resistance updates and convergence-rate motivation are prior work.
- Pérez Álvaro and Shen [arXiv:2612.13631v1](https://arxiv.org/abs/2612.13631) treat unweighted edge addition. Section 7 gives an exact result for two edges when four divides n and another for three when six divides n. Their shifted cycle Green function and two-contact Schur test are direct precedents. We use the preprint citation since we did not establish a journal issue.
- Bhoite, Dhuli, Werner and Kansanen [arXiv:2609.29790](https://arxiv.org/abs/2609.29790) study budgeted Kirchhoff-index augmentation by a semidefinite relaxation, rounding and greedy designs for general graphs.
- Le, van der Burg, Heidergott, Lindner and Zocca [arXiv:2603.26414v2](https://arxiv.org/abs/2603.26414) derive first-passage cost moments and gradients in Markov renewal models with random traversal costs. General moment identities and variance optimization already have prior art.
- Chen and Yang, [Ars Combinatoria 127 (2016), 315–328](https://dblp1.uni-trier.de/db/journals/arscom/arscom127.html), address the smallest Kirchhoff indices among unweighted tricyclic graphs. They do not pose a variable-strength spectral-gap maximization problem on a fixed cycle.

A negative search is not a priority proof. Public sources and previous manuscripts may use other formulations. We claim no resolution of a named open problem and no independent priority for the analytic tools. Automated access to the main Erdős site returned 403. A read-only search used the [public mirror](https://github.com/0bserver07/erdos-navigator), with 1,217 records and incomplete late entries. The three additional code search corpora were [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems). All searches here have limited coverage.

The traversal-cost study was returned directly by the thirteenth arXiv query. The new question is whether one can eliminate all antisymmetric mass and explicitly invert the ordered layer equations at a prescribed mean, including the half weight of the center site. The edge-addition sources address different design variables. We do not claim that reversible adsorption alone is a new model.

## 3. OEIS & Small-n Numerical Fingerprint (`novelty_probe.py oeis`)

Two absorbing surfaces, capacity measured over the whole path. The first straddling threshold from direct experiments is 14 divided by 3,13,27,45,67,93,123,157,195,237 on odd orders from 5 through 23, and 7 divided by 1,4,8,13,19,26,34,43,53,64 on even orders 6 through 24. Tested numerators, denominators and numbers of affine segments at unit mass (2,2,3,3,5,5,6,6,8,7,9,9,11 starting at 5), each also with decrements and differences. The denominator matches A271625 and A034856 are exact elementary quadratic sequences. Constant strings, arithmetic progressions and zero differences give numerous trivial matches including A000004 and A000027. The three segment-count queries returned null, rechecked via HTTP 200. These results do not give a previously solved storage or surface-escape optimizer.

## 4. Mathlib & Formal Conjectures Check (`novelty_probe.py mathlib`)

Local probes checked absorptionTime, firstPassage, hittingTime, groundedLaplacian, dirichletProblem, lapMatrix, occupationTime, markovReward, KacMoment, firstExitTime, birthDeath, adsorption, reflectingBoundary, absorbingBound and trapModel. Hits included graph Laplacians and unrelated absorbing sets. The three code-search repositories were queried for KacMoment, MarkovReward, groundedLaplacian, birthDeath, absorbingBoundary, occupationTime and firstExitTime. The public Erdős mirror search covered first passage, sorption, exit and holding times.

## 5. Final Novelty Verdict

OPEN_REFINEMENT. No prior solution found for the stated simultaneous mean, variance and fixed-capacity design problem on a path. The intended theorem should connect actual grounded equations to a single ordered design for one or two absorbing ends, with exact curvature, characterization and existence of optimal designs and sharp capacity thresholds from BoundaryBands. Relocation between perfect outlets has no cost, so uniqueness across outlet coordinates would be incorrect. These are mathematical models and not claims of experimental validation.
