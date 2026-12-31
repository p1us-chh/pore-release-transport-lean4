# Prior-art and novelty audit for PoreCriterion

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Discrete transport, first-passage fluctuations and spectral graph theory
- **Date Checked**: 2026-12-29

## Target and closest sources

The starting point is the previous rational PoreNetwork curvature identity. We ask which connected symmetric real conductance networks minimize the pooled mobile exit variance at equal site capacities. The starting site and the single outlet are sampled independently and uniformly. The average is taken before centering. The new issue is a necessary and sufficient empty-network invariant, its relation to resistance regularity in both directions, and a support test for every constrained optimizer. General KKT conditions, variance identities, and graph centralities are not novelty claims.

The original arXiv search script was used with first passage / variance / traversal costs, residence times on networks, Kemeny / second moment / graph, resistance regular / Laplacian, biharmonic distance / centrality, hitting-time minimization, Markov renewal / traversal / optimization, reversible adsorption, quenched traps, vertex weights and random target. Zenodo terms included hitting times and variance optimization, resistance regular networks, biharmonic distance, reversible adsorption, first passage in traps, Kemeny constant, Laplacian and mean first passage time allocation. Related records include [a graph source allocation problem](https://zenodo.org/records/24972587) and [distance random walks](https://zenodo.org/records/24731626). Web searches also used holding-time allocation, uniform random targets, sums of squared pseudoinverse entries, second-order consensus, trap residence and stationary first-passage fluctuations.

- [Khan and Haidar](https://arxiv.org/abs/2611.21670) address regularity consequences of a constant diagonal of the graph Green function in simple graphs. Here both counterexamples use positive **weighted** conductances. No inference about the unweighted case is intended.
- [Black, Lin, Nayyeri and Wong](https://arxiv.org/abs/2406.07574) and [Yi et al.](https://arxiv.org/abs/1709.02790) already connect squared inverse Laplacians to topology, centrality and second-order performance. The proposed invariant combines that diagonal with the Green potential of the ordinary diagonal.
- [Hunter](https://arxiv.org/abs/1208.4716) surveys Kemeny identities. [Bressloff](https://arxiv.org/abs/2503.01308) studies renewal at partially reactive targets. [Akimoto and Saito](https://arxiv.org/abs/1901.00624) give passage statistics in a different trap model. These motivate explicit distinctions between a random target and a fixed absorbing set.

## Exact checks, OEIS and formal corpora

SymPy checks use complete mobile/bound generators. The examples include the Frucht graph, Petersen graph, dodecahedron, complete bipartite graph, paths, stars, and weighted networks. The two-block counterexamples use within-block and between-block conductances in ratios 5:2:10 and 9:16:24. For unit trees of orders 2 through 10 the counts with constant score were 1 followed by zeros. This degenerate sequence was replaced by the range of the unscaled score multiplied by the order on two families, starting at order 3.

The path fingerprint 3,16,75,216,588,1280,2700,5000,9075,15120,24843, its shift by minus one and differences returned JSON null, separately confirmed with HTTP 200 after a null-handling exception. The star sequence 3,16,45,96,175,288,441,640,891,1200,1573 and the corresponding transforms match [A152618](https://oeis.org/A152618), [A152015](https://oeis.org/A152015) and [A144391](https://oeis.org/A144391). These are elementary polynomial overlaps and no claims of new sequences are made.

Mathlib probes for hittingTime, firstPassage, Kemeny, absorption, resistance regularity, biharmonic, matrix Laplacians, generalized inverses and Dirichlet problems returned stopping-time and graph infrastructure but no direct target. Searches across the three code repositories for resistance regular, first passage, Kemeny, biharmonic distance, adsorption, hitting time and variance minimization found first-passage percolation and pendulum timing, not this criterion. The Erdős mirror had no relevant term matches.

### Shared literature boundary

- Deng, Chang and Yang [arXiv:2605.24479](https://arxiv.org/abs/2605.24479) treat a single weighted chord on a possibly heterogeneous cycle. Their Pareto design question, resistance updates and convergence-rate motivation are prior work.
- Pérez Álvaro and Shen [arXiv:2612.13631v1](https://arxiv.org/abs/2612.13631) treat unweighted edge addition. Section 7 gives an exact result for two edges when four divides n and another for three when six divides n. Their shifted cycle Green function and two-contact Schur test are direct precedents. We use the preprint citation since we did not establish a journal issue.
- Bhoite, Dhuli, Werner and Kansanen [arXiv:2609.29790](https://arxiv.org/abs/2609.29790) study budgeted Kirchhoff-index augmentation by a semidefinite relaxation, rounding and greedy designs for general graphs.
- Le, van der Burg, Heidergott, Lindner and Zocca [arXiv:2603.26414v2](https://arxiv.org/abs/2603.26414) derive first-passage cost moments and gradients in Markov renewal models with random traversal costs. General moment identities and variance optimization already have prior art.
- Chen and Yang, [Ars Combinatoria 127 (2016), 315–328](https://dblp1.uni-trier.de/db/journals/arscom/arscom127.html), address the smallest Kirchhoff indices among unweighted tricyclic graphs. They do not pose a variable-strength spectral-gap maximization problem on a fixed cycle.

A negative search is not a priority proof. Public sources and previous manuscripts may use other formulations. We claim no resolution of a named open problem and no independent priority for the analytic tools. Automated access to the main Erdős site returned 403. A read-only search used the [public mirror](https://github.com/0bserver07/erdos-navigator), with 1,217 records and incomplete late entries. The three additional code search corpora were [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems). All searches here have limited coverage.

## Assessment

The edge-cost framework of Le et al. is a particularly close methodological precedent. A vertex delay can be encoded in outgoing edge costs. The more specific claims here concern exact curvature on a fixed-mass simplex, the resulting graph invariant and the failure in both directions of a plausible test based on empty outlet means. The network-augmentation papers optimize edges, not allocations of reversible holding capacity. No exact prior theorem was identified in the checked sources. A formalization or an algebraic specialization alone does not establish publishability.
