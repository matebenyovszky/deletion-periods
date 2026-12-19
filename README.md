# Deletion, periods and reciprocal sums in minimal covering systems

[Máté Benyovszky](https://orcid.org/0009-0001-5301-6140) · Preprint · 19 December 2026 · v1.0.0

[Read the paper](supplement/paper/paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25425745) · [LaTeX source](supplement/paper/paper.tex) · [Lean 4 proofs](supplement/lean/) · [Computation guide](supplement/paper/REVIEW.md)

Theorem 8 bounds the least common multiple of a proper subset of *r* moduli by **9 · 2^(r−5)** when the subset and its ambient set each admit a minimal covering system with distinct moduli greater than one. The paper gives equality constructions in specified size ranges. It also derives the distribution of reciprocal sums for the maximum-period family using [Jordan Pollard's classification](https://github.com/jpollard-cs/open-math-agents/blob/0cf017449f852a71f88972ef70d9e51fcf6cdbf1/research/proof-manuscripts/covering-systems/erdos1189-largest-modulus-spectrum.md#L50-L62).

The first two theorems explain deletion results previously released in the Lean supplements of [the first preprint](https://doi.org/10.5281/zenodo.25182508) and [its revision](https://doi.org/10.5281/zenodo.25344241). The maximum-period restriction matters. The general reciprocal-sum problem in Erdős 1189(iii) remains outside the scope of these distribution results.

## Reproduce the checks

The [supplement](supplement/) directory contains the unpacked Zenodo archive. With Python 3.12, run the following in a fresh checkout before building any dependencies.

    cd supplement
    python -I -B audit_package.py

This checks 355 manifest entries and the archived evidence. For an actual recompilation and kernel replay of the 325 project modules, see the [Lean instructions](supplement/lean/README.md). The [SAT and enumeration notes](supplement/paper/SAT-REPLAY.md) cover the separate computational checks. The [release hashes](release-sha256.txt) apply to the two Zenodo files, including the original ZIP.

## Authorship and reuse

Máté Benyovszky directed the project and takes responsibility for the manuscript. OpenAI Codex and Anthropic Claude contributed proofs, searches, formalization, writing and checks. The paper describes these contributions and their limits. The author has not personally verified every step. Kernel replay checks the formal statements. This preprint has not been externally peer-reviewed.

The paper and original material are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Adapted Formal Conjectures definitions retain their [Apache 2.0 licence](supplement/lean/LICENSE-formal-conjectures). Please cite the [preprint](https://doi.org/10.5281/zenodo.25425745) and identify the version of the supplement used.

