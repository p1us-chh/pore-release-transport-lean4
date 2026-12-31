# Prior-art and novelty audit for PoreReturn

- **Status**: `FALSIFICATION_TARGET`
- **Domain**: Reversible transport, constrained variance design, parametric quadratic programming
- **Date Checked**: 2026-12-30

## Question and status

This is a falsification of a natural extrapolation from the unit path. The question asks whether the random-target variance optimizer always has nested support as capacity increases, and whether every positively weighted path has interval support. These are questions raised by the present project. We did not identify a named conjecture or a published claim of either assertion. The costs are those of the unmodified random-target model. We also test a separate shifted-price law for use in a larger-network construction. That auxiliary calculation does not change either counterexample.

The target gives the entire support schedule, including all breakpoint conventions, on an unweighted twelve-vertex broom and on the six-vertex path with edge rates 2, 1, 8, 3, 5. A coordinate is occupied, strictly decreases, vanishes on an interval and then returns. The six-vertex path also has a genuine hole at capacity 9/2.

## Search and closest work

The local probes completed twelve additional arXiv queries and ten Zenodo queries. Keywords included first-passage time, hitting time, variance optimization, path, tree, random walks, adsorption, network, nonmonotone optimal allocation, reentrance, active sets, quadratic programs, LARS solution path, holding time, reversible occupation, graph Laplacian, blow-up, twin vertices, Kemeny and effective resistance. Web searches covered the same topics with Markowitz, critical line, optimal trapping, growth, re-entry and a MathOverflow-restricted query. Earlier studies of the related nested-allocation question were consulted as well.

- [Le et al.](https://arxiv.org/abs/2603.26414v2) study variance, gradients and optimization of traversal costs on random walks. [Chiclana and Peres](https://arxiv.org/abs/2312.07726v4) bound hitting-time variance for simple random walks. [Beveridge et al.](https://arxiv.org/abs/2508.02804) identify broom extremizers for discrete-time accessibility at fixed diameter. These works differ in model, objective or design variable.
- Changes in support for a parametric convex problem are familiar. Relevant references include [Least Angle Regression](https://arxiv.org/abs/math/0406456), [Mairal and Yu](https://arxiv.org/abs/1205.0079) on the Lasso path and [Schmelzer](https://arxiv.org/abs/2612.22982v2) on critical-line methods. The active-set and interpolation principles are not being claimed as new.
- Spectral decompositions for graph blow-ups are also classical. See [Spectra of the blow-up graphs](https://arxiv.org/abs/1412.0319) and [Laplacian quantum walks on blow-up graphs](https://arxiv.org/abs/2504.11585). This module uses a shifted certificate on the base tree only.
- PoreCriterion supplies the exact first variation for these transport laws. The earlier PorePath model assumes unit edge rates. PoreNesting's sharp order eight concerns arbitrary external fields. TreeBroom shows that a single leaf's small inward move can fail at the uniform load from order twelve. Here the question is whether an actual global optimizer loses and regains the same site. None of these earlier conclusions implies the counterexample.

## Numerical fingerprints

An exact Python sweep in normalized mass used fraction-free linear solves and rational event times. On the unlabelled trees of orders 2 through 17 the counts below were observed. Each sequence was probed in OEIS directly, shifted by minus one, and through its first differences. No matching entries were returned. HTTP 200 JSON null responses were checked separately when the probe reported a null handling error.

- Returns to a previously lost site. Orders 1 through 11 have zero cases, using a zero convention at order 1. Orders 12 through 17 have 1, 1, 1, 8, 9, 71.
- A decreasing physical coordinate. The initial eleven zero terms are followed by 2, 5, 16, 81, 250, 790.
- A decreasing coordinate after the mass normalization. The initial eleven zero terms are followed by 2, 6, 30, 103, 302, 900.

These are exploratory counts. The theorem does not assert a minimal tree order for returns. The accompanying experiment repeats the return census through order 12, checks all finite and limiting breakpoint inequalities using independent exact grounded solutions, and reconstructs all three schedules.

## Formal collections

Local Mathlib probes included SimpleGraph.blowUp, SimpleGraph.clone, uniformExpansion, Kemeny, timeChange, hittingTime, SimpleGraph.pathGraph, Finset.sum_product, Fintype.sum_prod_type, PoreNesting, inverseMMatrix and activationPath. The [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems) repositories were checked for graph blow-ups, Laplacian spectrum, stationary distributions, effective resistance, Markowitz, weighted paths, holding times, variance minimization, active sets and hitting times. Blow-up terminology occurred in the formal Erdős collection. The public Erdős site returned HTTP 403. A read-only [mirror](https://github.com/0bserver07/erdos-navigator) with 1,217 entries did not identify the transport question.

## Assessment

The search did not locate these support reversals in the specified adsorption model. This result tests a natural proposed generalization of an earlier exact unit-path law. No priority or general novelty for active-set changes is inferred.
