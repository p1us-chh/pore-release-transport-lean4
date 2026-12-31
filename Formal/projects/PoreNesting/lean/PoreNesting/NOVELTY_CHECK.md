# Prior-art and novelty audit for PoreNesting

- **Status**: `OPEN_REFINEMENT`
- **Domain**: First passage, quadratic allocation, discrete potential theory, chemical graphs
- **Date Checked**: 2026-12-30

## Scope of the claim

For the random-target variance kernel B = 2 C G + 2 n G², consider minimization of zᵀ B z / 2 + hᵀz on positive mass slices. Here G is the centered Green matrix and C = n tr G. The original adsorption problem uses h = score and z = x / (1+K/n). The stronger robust question quantifies over every fixed h. The candidate characterizes that property by a maximum principle, derives a sufficient entrywise Green test and gives an exact tree criterion, complete with the sharp order threshold 8 and the site-to-site switches it permits. A bad linear field at order 8 is not evidence of failure at that order for the physically specified h.

## Search and nearby results

The first set of repository probes completed 14 arXiv and 12 Zenodo searches on first passage, variance optimization, random targets, Kemeny, occupation, trapping, adsorption, continuous-time walks, active sets, positive cones, LARS regression, re-entry, critical lines, parametric quadratic programming and graph blow-ups. A second set added 12 arXiv and 10 Zenodo searches on potential kernels, inverse M-matrices, external fields, Buyarov and Rakhmanov, monotonicity, equilibrium measures, remoteness, maximum transmission, Wiener index, brooms, and leaf hitting times. Web searches covered those topics, including the Frostman maximum principle, monotone supports, resource allocation, portfolio frontiers and MathOverflow.

- [Horváth](https://arxiv.org/abs/1611.02824) uses Frostman's maximum principle in the potential-theoretic study of quadratic programming. Its classical terminology is appropriate after shifting a finite kernel by a constant, which leaves all comparisons unchanged on a mass slice.
- [Buyarov and Rakhmanov](https://doi.org/10.1070/sm1999v190n06ABEH000407) analyze the dependence of a logarithmic equilibrium measure on its mass in a fixed external field. We make no priority claim for monotonicity as a theme in potential theory.
- [Efron, Hastie, Johnstone and Tibshirani](https://arxiv.org/abs/math/0406456) consider a positive-cone condition for regression paths. [Schmelzer](https://arxiv.org/abs/2612.22982v2) studies the critical-line method for mean-variance portfolios. Quadratic optimization with changing active sets is well established.
- [Le et al.](https://arxiv.org/abs/2603.26414v2) address variance and gradients for random traversal costs. The finite adsorption criterion and its Green form used here were obtained in the earlier PoreCriterion module.
- [Barefoot, Entringer and Székely](https://www.sciencedirect.com/science/article/pii/S0166218X97000681) obtain extremal ratios involving the Wiener index and leaf transmission. [Allie et al.](https://arxiv.org/abs/2611.27685) consider remoteness under constraints on segment sequences. TreeRelease and TreeBroom, used as local dependencies, treat a leaf score and the discrete Wiener frontier respectively. The linear combination tested for robust allocation is distinct from the leaf transfer score.

## Numerical and formal checks

An independent Python implementation enumerated the 13,187 free trees from 2 to 15 vertices. It checked the off-diagonal Green maximum, simple switches with exact rational witnesses for all strictly violating trees, and the signs of the equilibrium direction on every nonempty coordinate face through order 9. It also checked all faces of 108 small connected weighted networks with at most four vertices. The following fingerprints start at order 1 with a zero convention. Each was queried via OEIS in direct, minus-one and successive-difference forms. No matching sequence was returned, including separate HTTP 200 JSON null checks after the probe's null handling error.

1. Minimum tree margin 2W + n(n−1) − n max H is 0, 2, 5, 8, 10, 10, 6, −2, −17, −38, −69, −108, −160, −222, −300.
2. Counts with negative margin are 0, 0, 0, 0, 0, 0, 0, 2, 13, 43, 119, 332, 900, 2394, 6270.
3. Counts with zero margin are 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 8, 0, 27.

Local Mathlib searches included maximumPrinciple, potentialKernel, equilibriumMeasure, MMatrix, monotoneSupport, WienerIndex, lapMatrix, SimpleGraph.IsTree, IsCompact.exists_isMinOn, LARS, Kemeny, first passage, occupation time and Markowitz. Searches in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [the Erdős repository](https://github.com/teorth/erdosproblems) included inverse positivity, Green matrix, monotone support, active sets, Kemeny, hitting times, quadratic programming, LARS regression, mean variance and reentry. A result on lattice Hodge decomposition concerns a different purpose. The Erdős site returned HTTP 403. A read-only [mirror](https://github.com/0bserver07/erdos-navigator) containing 1,217 records yielded no relevant match.

## Assessment

The proposed refinement is the application to the specific adsorption Hessian, its Green-entry certificate and its exact reduction to a sharp leaf-distance test on every unit tree. Neither an exhaustive literature search nor priority for generic convex or potential-theoretic arguments is claimed.
