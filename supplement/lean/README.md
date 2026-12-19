# Replaying the combined Lean supplement

This supplement contains 325 distinct source modules. Of 283 modules from [the earlier deposit](https://doi.org/10.5281/zenodo.25344241) and 150 from the spectrum development, 112 coincide byte for byte. The four additional files are DeletionPeriod, DeletionSharp, Histogram and HistogramFinite. No precompiled local object is included. P1-inputs.sha256 lists the 111 base files used by the period development.

Use the pinned Lean 4.33.1 toolchain with the Mathlib revision and dependencies in lake-manifest.json already built. From this directory in a prepared Lake environment run

    lake env python -B replay.py

Alternatively put lean on PATH, set LEAN_PATH to the prepared dependency library directories and run `python -B replay.py`. Use Python 3.10 or later. No local project modules should be on LEAN_PATH. The driver creates a fresh temporary directory. To retain outputs pass the name of a directory that does not exist yet. REPLAY_JOBS defaults to 2. Each Lean process uses two threads. The scheduler waits for imported objects before building dependants. The order of diagnostics may vary.

The recorded run started with six workers. The two RESUME markers document restarts under memory pressure. At the first marker 303 successful builds and 191 successful replays were recorded. Ten more builds succeeded using two workers. The remaining 12 builds and 134 replays used a single worker. On each restart only objects of logged successful builds from this run were copied to a fresh directory, with the toolchain version and all source hashes checked again. All unlogged objects were excluded, including any that finished after the interruption. No object from the previous 323-module archive or another session was used. The log combines successful checks across those restarts. To reproduce in one uninterrupted run, set REPLAY_JOBS to 1. Some of the period-120 checks use tens of gigabytes of memory in a single process.

For each project module the driver checks the number and contents of the printed axiom reports, compiles the source, then invokes LeanChecker.replayFromImports through the imported LeanChecker module. It permits propext, Classical.choice and Quot.sound. It checks each new module against its own imports. This is a replay by Lean's kernel on prepared dependencies, with no second implementation of the kernel.

## Statements to inspect

* Theorems 1 and 2 use AuditFinal.lean and Parity.lean. The statements were disclosed in the previous releases.
* Theorem 8 uses privateBound and properBound in DeletionPeriod.lean, and sharp in DeletionSharp.lean. Attain includes a proper inclusion, both sizes and the exact least common multiple. There is no claim of the smallest possible host size.
* Theorem 10 and the peaks of Theorem 11 use the spectrum development ending in OddSpectrumPeak.lean. Theorem 11 uses histogramExact for indices and sumHistogramExact for reciprocal sums at every k ≥ 7. HistogramFinite supplies distinct direct computations for k = 7 through 12.


The formal statements do not certify every intermediate count in the paper's separate numerical examples or every sentence of the manuscript.
