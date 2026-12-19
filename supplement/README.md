# Deletion, periods and reciprocal sums in minimal covering systems

[Máté Benyovszky](https://orcid.org/0009-0001-5301-6140) · Preprint and reproducibility supplement · 19 December 2026

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Proof and computation guide](paper/REVIEW.md) · [Lean reproduction](lean/README.md)

A proper minimal-covering subset of size r has period at most 9 · 2^(r−5). Theorem 8 supplies constructions attaining this bound for r = 9 and ambient size at least 13, and for r ≥ 10 and ambient size at least r + 3. The last two theorems count reciprocal sums and their multiplicities in the family of unrestricted maximum-period sets.

The first two theorems give written proofs of statements previously disclosed in the [first](https://doi.org/10.5281/zenodo.25182508) and [second](https://doi.org/10.5281/zenodo.25344241) supplementary deposits. The distribution results build on [Jordan Pollard’s binary classification](https://github.com/jpollard-cs/open-math-agents/blob/0cf017449f852a71f88972ef70d9e51fcf6cdbf1/research/proof-manuscripts/covering-systems/erdos1189-largest-modulus-spectrum.md#L50-L62).

## Check the archive

Extract to a clean directory and run the following command at its root before adding files or building dependencies. Use Python 3.12 without optimization.

    python -I -B audit_package.py

This checks the file manifest, the source hashes in the supplied log and the recorded outcomes. It does not invoke Lean or the SAT solver. For fresh runs use the guides above. Rebuild the paper from the paper directory with Tectonic using `tectonic -X compile paper.tex`. PDF metadata can depend on the build date.

## Authorship and reuse

Máté Benyovszky directed the project and takes responsibility for the manuscript. OpenAI Codex and Anthropic Claude contributed to proofs, writing, searches, formalization and verification. The paper describes the division of work and limits of the checks. No external referee verdict is implied.

The paper and original material are provided under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Adapted Formal Conjectures definitions retain their [Apache 2.0 license](lean/LICENSE-formal-conjectures). The archive includes no third-party solver binaries. Cite the paper and identify the version of the supplement used.

