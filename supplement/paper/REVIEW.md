# Which claims can be checked?

All paths below are relative to the extracted archive. Section 8 of the [paper](paper.pdf) describes the computational checks. Its last section describes AI contributions.

| Claim | Prior material | Evidence included |
|---|---|---|
| Theorems 1 and 2, exact deletion spectrum and prescribed inclusions | [Version 1](https://doi.org/10.5281/zenodo.25182508) disclosed the pair construction and a conditional spectrum result. [Version 2](https://doi.org/10.5281/zenodo.25344241) discharged the remaining conditions. | See [Parity](../lean/Parity.lean) and [AuditFinal](../lean/AuditFinal.lean), especially exactPairs, exactSpectrum and exactThreshold. The paper presents the written arguments. |
| Theorem 8, period with a private assignment leaving a hole | The heights inequality, the nine-element example and the odd-factor-three saturation argument have earlier sources. The ambient set imposes an additional restriction. | [Upper bound and equality](../lean/DeletionPeriod.lean), [attainment](../lean/DeletionSharp.lean). The restrictions on ambient size suffice for the constructions. The minimum ambient size is not determined. |
| Lemma 9 | The earlier saturation result | [OddSaturated](../lean/OddSaturated.lean) |
| Theorem 10 | [Pollard, §2](https://github.com/jpollard-cs/open-math-agents/blob/0cf017449f852a71f88972ef70d9e51fcf6cdbf1/research/proof-manuscripts/covering-systems/erdos1189-largest-modulus-spectrum.md#L50-L62) parametrizes all maximizers. | [Spectrum and multiplicities](../lean/OddSpectrumStatement.lean), reciprocalSpectrumIff and reciprocalMultiplicity. We count sets of moduli, with each set counted once regardless of the number of coverings. |
| Theorem 11 | A consequence of the same classification | [Peak sums](../lean/OddSpectrumPeak.lean), [all histogram counts for k ≥ 7](../lean/Histogram.lean) and [direct checks for k = 7 through 12](../lean/HistogramFinite.lean). |

These are specific consequences and refinements of cited work. No priority claim follows from the absence of an earlier formula in the sources checked. The distribution is restricted to the extremal family. The unrestricted reciprocal-sum problem is different.

## Reproduce the computations

From the paper directory use Python 3.12 in a clean virtual environment with assertions enabled. The first four commands use only the standard library.

    python -I -B recheck.py
    python -I -B table.py ../lean
    python -I -B solver_free.py e8.log
    python -I -B check_small.py
    python -I -m pip install -r requirements.txt
    python -I -m pip check
    python -I -B union_sat.py
    python -I -B e8_sat.py

Compare standard output with the files recheck.out, table.out, solver_free.out, check_small.out, union.out and e8.out. [SAT methods and input hashes](SAT-REPLAY.md) explains the 34 examples. The SAT scripts emit no proof traces. Enumeration using the same sample and different algorithms agrees on 428 membership tests and 98 set–prime comparisons.

The catalogue computation counts 1,728 and 74,672 source assignments up to translation. The program table.py reads the included lists. Completeness of the catalogue uses the separate formal proof. The program recheck.py assumes the binary classification when checking the distribution. It visits 261,972 sets for sizes five through twenty.

See the [Lean guide](../lean/README.md) for a fresh build. The recorded log combines successful checks from one computation with two restarts. The supplied checks do not establish that each informal assertion is identical to a formal statement.

