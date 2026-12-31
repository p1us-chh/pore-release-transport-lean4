# Variance-Optimal Reversible Adsorption in Pore Networks

<!-- zenodo:begin -->
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25830199-2878B5)](https://doi.org/10.5281/zenodo.25830199)

[Archived software and manuscript](https://doi.org/10.5281/zenodo.25830199) · [Release v1.0.0](https://github.com/p1us-chh/pore-release-transport-lean4/releases/tag/v1.0.0)

The archived PDF identifies the release by version. The PDF on the main branch cites its assigned Zenodo DOI. Both use the same proofs and checks.
<!-- zenodo:end -->

[Manuscript](Paper/Manuscript.pdf) · [LaTeX](Paper/Manuscript.tex) · [Module index](Formal/INDEX.json) · [GitHub](https://github.com/p1us-chh/pore-release-transport-lean4)

Haohe Chen · Independent Researcher, Shanghai 200336, China · [ORCID 0009-0007-5511-6050](https://orcid.org/0009-0007-5511-6050)

Distributing a fixed adsorption capacity changes the variance of release times on a weighted network. The paper treats a uniformly sampled outlet and a fixed absorbing set separately. It gives a criterion for the uniform allocation, sharp tree bounds, a site that empties and refills, path localization and a single interval of active layers at a fixed mean.

The formal statements start from finite moment equations. The interpretation as a reversible adsorption model and the figures are explained in the manuscript. The exact checks read both tabulated sequences of support changes from the TeX file and verify eight affine pieces for each network.

## Results and locked sources

The archive includes 10 primary Lean 4.36.0 targets across 10 isolated Lake projects and 8,380 lines in their `Proof.lean` files. Each link opens a target folder containing the fixed definitions, target, proof, verification entry points, novelty record and an independent experiment. The last column counts proof lines.

| Module | Paper and result | Lines |
| --- | --- | ---: |
| [PoreCriterion](Formal/projects/PoreCriterion/lean/PoreCriterion/) | 2 · Real curvature, uniformity and separating examples | 1,071 |
| [PoreNetwork](Formal/projects/PoreNetwork/lean/PoreNetwork/) | 1–2 · Rational moments and stored initial distribution | 558 |
| [TreeRelease](Formal/projects/TreeRelease/lean/TreeRelease/) | 3 · Leaf transfer and equality cases | 1,095 |
| [TreeBroom](Formal/projects/TreeBroom/lean/TreeBroom/) | 3 · Lower Wiener envelope and reversals | 870 |
| [PoreNesting](Formal/projects/PoreNesting/lean/PoreNesting/) | 4 · Maximum principle and tree criterion | 674 |
| [PoreReturn](Formal/projects/PoreReturn/lean/PoreReturn/) | 4 · Two verified support paths | 663 |
| [PorePath](Formal/projects/PorePath/lean/PorePath/) | 5 · Central interval and recursion | 1,117 |
| [PoreLimit](Formal/projects/PoreLimit/lean/PoreLimit/) | 5 · Thresholds, localization and limits | 680 |
| [SurfacePath](Formal/projects/SurfacePath/lean/SurfacePath/) | 6 · Physical reduction with permanent absorbing sets | 1,038 |
| [BoundaryBands](Formal/projects/BoundaryBands/lean/BoundaryBands/) | 6 · Activation of ordered layers | 614 |

`python Checks/check_returns.py` needs only the Python standard library. It reads the exact rational values in `Paper/Manuscript.tex`. Both illustrations are drawn by TikZ from the mathematical descriptions in that file. The manuscript uses the [journal's LaTeX template](https://match.pmf.kg.ac.rs/prepare.html). Editorial metadata are unassigned.

## Reproduction

Use Python 3.13 in a clean environment. Extract or clone to a short writable path. The following checks need no Lean build. Python assertions must be enabled.

```sh
python reproduce.py --integrity-only
python -m pip install -r Formal/requirements.txt
python reproduce.py --python-only
python reproduce.py --paper-only
```

The first command checks file hashes, locked file contents, proof hashes, guards and local copies of dependencies. The next checks use the original module experiments. The last command uses pdfLaTeX from a full TeX Live 2025 installation, makes three passes in a temporary directory and saves `build/Manuscript.pdf`. Add `--strict-pdf` to require a byte match on the same TeX system. Different font and engine releases may produce different bytes.

A full proof replay needs Git, Elan, Lean 4.36.0, Lake and the matching Mathlib dependency tree. With a prepared Lake packages directory, pass its path to `--packages`. For a new installation with network access use `--cache`.

```sh
elan toolchain install leanprover/lean4:v4.36.0
python reproduce.py --lean-only --cache
```

Use `python reproduce.py --packages PATH` to run the proofs, experiments and manuscript build together. For a single target use `python Formal/replay.py --only NAME --packages PATH`. The driver invokes the original guard, checks its axiom report and runs `lake env leanchecker` on each named proof. Some byte-locked Lake files list historical roots. Build the named targets through the driver. Only sources in the dependency closure are supplied. Preserve line endings. Formal replay verifies the stated propositions. The correspondence with the mathematical model remains a question for the reader.

No external data, model access or private credentials are needed. The manuscript describes the use of AI in research and writing.

## License and citation

The [MIT license](LICENSE) applies to the original software. The article, figures and any third-party class, template or dependency retain their own rights. Cite the author, paper title, repository and the exact archived software version used for a computation.
