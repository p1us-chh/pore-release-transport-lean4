# Prior-art and novelty audit for TreeBroom

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Extremal trees, mathematical chemistry and first-passage variance
- **Date Checked**: 2026-12-30

## Scope

The mark r may be any vertex. Its transmission H is the sum of all distances from r. The claimed discrete frontier gives the least Wiener index W at every integer H, with an explicit realization, an equality classification by two adjacent hubs and a squared profile defect. A related claim identifies the full support function min(c W − n H) for real c ≥ 0 and all marked minimizers. At c = 4 the transport identity of TreeRelease yields a sharp minimum signed leaf gap, including the first negative gap at order 12. TreeRelease bounds the best inward gap on each tree. Here the choice of the tree and mark is adversarial.

## Closest prior results

- [Barefoot, Entringer and Székely, 1997](https://www.sciencedirect.com/science/article/pii/S0166218X97000681) already determine extremal ratios including W divided by leaf transmission. Brooms are classical extremal objects in that work. This paper is particularly relevant because the minimum ratio defines one supporting ray. The current question prescribes the integer transmission before optimizing W, including values between successive supporting points.
- [Beveridge, Bridenbaugh and Holcombe Pomerance](https://arxiv.org/abs/2508.02804) obtain broom and double-broom extremizers for accessibility time at fixed diameter using a discrete-time walk. [Borovićanin et al.](https://arxiv.org/abs/2507.17885) and [Schubr](https://doi.org/10.5281/zenodo.25638979) address Wiener maximization with prescribed diameter. [A New Formula for the Hitting Time Index of Broom Graphs](https://www.mdpi.com/2227-7390/14/12/2174) studies a different invariant for simple random walks on the broom family.
- [Allie et al.](https://arxiv.org/abs/2611.27685) optimize proximity and remoteness at fixed segment sequence. [Zhang](https://doi.org/10.5281/zenodo.25422084), [Xie](https://doi.org/10.5281/zenodo.24742201) and [Schubr](https://doi.org/10.5281/zenodo.25313218) address extreme differences, variance and path bounds for transmissions. None of the statements identified in the search specifies W at each possible marked H.
- The same data occur in random trees and phylogenetics. [Munsonius](https://arxiv.org/abs/1101.2570) studies path length and the Wiener index in random split trees. The [total cophenetic index](https://arxiv.org/abs/1202.1223) sums common ancestor depths over leaf pairs. The present profile includes all vertices, including vertices of degree two. Majorization and sorted subtree sizes are established techniques. We claim no novelty for the convexity argument by itself.

## Search record

The original repository probes completed 15 arXiv queries and 19 Zenodo queries, and were supplemented by web and arXiv full-text searches. Terms included Wiener index, distance sum, maximum transmission, leaf status, remoteness, proximity, mean or average distance, Barefoot, extremal ratios, broom, double broom, prescribed transmission, total and internal path length, ordered subtree sizes, majorization, tree balance, Sackin, cophenetic, fixed root, hitting time, variance, pendant edge, first passage and tree optimization. Among the arXiv hits were fixed-diameter brooms, random split trees, planar graphs, variable Szeged indices, binary-tree ratios and tree transmission irregularity. Recent Zenodo hits included the records linked above. A MathOverflow-restricted query did not identify the stated fixed-transmission problem.

Local Mathlib probes included SimpleGraph.IsTree, SimpleGraph.IsAcyclic, SimpleGraph.dist, starGraph, isTree_iff_connected_and_card, antitone_sort, orderIsoOfFin, sum_range_pow, Wiener, broom, pendant, hittingTime, Remoteness, transmission, maximumTransmission and averageDistance. We searched [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [the Erdős repository](https://github.com/teorth/erdosproblems) for broom graph, maximum transmission, Wiener index, remoteness, pendant vertex, proximity and remoteness, distance sum, terminal vertex and hitting time variance. Results included a Wiener-index definition and other graph conjectures. The Erdős site returned HTTP 403. A [static mirror](https://github.com/0bserver07/erdos-navigator) with 1,217 records yielded no direct match to these tree questions.

## Integer tests and OEIS

A Python test before locking enumerated 5,445 free trees with 72,142 marked vertices for n = 3 through 14. It checked all integer transmissions in range, compared extremizers with exact distance data, tested all support breakpoints and sample intermediate slopes, and solved the empty Laplacian equations exactly through n = 10. A preceding scan included leaf gaps through order 17.

The following two fingerprints were queried in OEIS in direct, minus-one and successive-difference forms with the repository probe. All six had no matching records, including HTTP 200 JSON null responses independently checked after the probe's null handling error.

1. Worst signed leaf score gap for n = 1 through 17, with a placeholder zero at n = 1, is 0, 0, 1, 4, 7, 10, 13, 16, 14, 10, 4, −4, −22, −44, −70, −100, −145.
2. Minimum W with H = n−1 + floor((n−1)(n−2)/4) for n = 1 through 14 is 0, 1, 4, 10, 16, 28, 42, 57, 76, 103, 128, 146, 196, 236.

## Assessment

The fixed-transmission frontier, its exact spanning family and defect estimate, and the complete sign transition in the transport specialization are proposed as refinements. The search cannot rule out earlier equivalent results and does not establish priority or settle a named conjecture.
