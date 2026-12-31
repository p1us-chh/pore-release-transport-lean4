# Prior-art and novelty audit for TreeRelease

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Mathematical chemistry, tree distances and reversible adsorption
- **Date Checked**: 2026-12-30

## Exact scope

For an unweighted tree let D(v) be the sum of distances from v to all vertices, and W its Wiener index. The main question is whether (n−1) min over leaves of D(v) is at most 3W−n(n−1), with equality precisely on paths and equal-arm subdivided stars. The transport question concerns the largest inward change in the previously defined empty score along a leaf edge, its sharp linear lower bound in W, the resulting score range and the exact finite-step variance change. The general score criterion is the existing PoreCriterion result. The Wiener formula, its minimum at a star, the commute identity and the transmission change across a tree edge are classical tools.

## Search and close references

The repository probe was run before locking. Successful arXiv conjunctions included tree / first passage / variance / optimization, hitting time / Wiener index / trees, biharmonic index / trees / extremal, random target / variance / tree, resistance regular / tree, hitting time / variance / tree, biharmonic distance / centrality / trees and Markov renewal / Kemeny / variance. Follow-up API searches including minimum leaf, leaf status, pendant vertex, reversible adsorption, hitting times, occupation time and balanced spider reached HTTP 429. These are unavailable results. Web and arXiv full-text searches covered those terms again, using status, transmission, sum of distances, minimum over pendant vertices, hitting-time asymmetry, graph Green functions, holding times, variance minimization, Wiener index, extremal trees, and a MathOverflow-restricted query. Zenodo probes included first passage / tree / variance, hitting time / tree / centrality, resistance regular / trees, biharmonic distance / trees, adsorption / random walk / optimization, Kemeny / trees, Wiener index / hitting time, minimum leaf status, pendant vertex / transmission / tree and minimum leaf / Wiener index.

- [Georgakopoulos and Wagner](https://arxiv.org/abs/1302.3212) connect ordinary random-walk hitting times, vertex centrality and the Wiener index. Their discrete-time walk uses a different clock.
- [Guo and Zhou](https://arxiv.org/abs/2008.00438) minimize distances summed over leaves, with a freely chosen starting vertex. Here the starting vertex is a leaf and the sum includes all vertices.
- [Damnjanović, Xu and Xu](https://arxiv.org/abs/2512.13585) maximize W among transmission-irregular trees. [Tamura, Palacios and Petojević](https://arxiv.org/abs/2610.05663) and [their follow-up](https://arxiv.org/abs/2612.03860) study the hitting-time index and transmission asymmetry. Their star and path extremizers belong to a different objective.
- [Zhang](https://doi.org/10.5281/zenodo.25422084) studies ranks of transmissions and differences of sums using centroid branches, and [Xie](https://doi.org/10.5281/zenodo.24742535) reports a formal extremal theorem on total transmission irregularity. We checked the record descriptions and searched Zhang's manuscript for the related leaf, Wiener, spider and minimum-transmission statements. Neither record identified the leaf-restricted inequality here.
- [Chiclana and Peres](https://arxiv.org/abs/2312.07726) and [Chiclana](https://arxiv.org/abs/2605.17513) bound fluctuations of hitting times. [Black et al.](https://arxiv.org/abs/2406.07574) study biharmonic distances, including edge centrality. [Le et al.](https://arxiv.org/abs/2603.26414v2) give random traversal-cost moments and gradients. We claim no general novelty for those analytic methods.

## Numerical fingerprints and OEIS

An integer NetworkX census through 17 vertices gave the minimum, over trees, of the maximum leaf score difference as 0,0,1,4,9,16,25,36,49,64,81,100,121,144,169,196,225 from n=1, using a placeholder zero when no edges exist. The sequence, its minus-one shift, and its successive differences were queried with the original probe. The first two returned JSON null (separate HTTP 200 checks after the probe's null handling error). Differences included A004273, A025115 and A058813. Starting instead at three, the three probes include the familiar [A000290](https://oeis.org/A000290), [A005563](https://oeis.org/A005563) and [A005408](https://oeis.org/A005408). The corresponding equality counts of the transmission bound at n=2 through 14 are 1,1,2,2,2,3,2,3,3,3,2,5,2. The probes included A076984 for the direct sequence, A023645 and others for the shift, and no result for differences. These overlaps have elementary arithmetic explanations. No new sequence is claimed. The accompanying experiment uses integer distances on 5,446 trees and independent rational solves for 49 full two-state models.

## Formal collections

Mathlib probes found SimpleGraph IsTree, IsBridge, IsAcyclic, star graphs and lapMatrix. Individual searches included hittingTime, Kemeny, resistanceRegular, biharmonic, WienerIndex, Wiener and IsPendant. The public repositories [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib), and [Erdős problems](https://github.com/teorth/erdosproblems) were searched for first passage, hitting time, biharmonic, resistance regular, Kemeny, Wiener index, leaf centrality, adsorption and variance minimization. Results included the computability of the Wiener index, first-passage percolation and pendulum timing. The main Erdős site returned 403. A secondary read-only [mirror](https://github.com/0bserver07/erdos-navigator), with 1,217 entries, yielded no relevant hitting-time, sorption, first-passage or resistance matches.

## Assessment

The checked literature did not identify this particular sharp transmission bound restricted to leaves, its equality classification, or the resulting variance-exchange theorem. The statement is proposed as an open refinement of known topics. The search is necessarily incomplete and does not certify priority or resolution of a named published conjecture.
