# Transfer diagnostic for 34 selected inputs

19 December 2026. Codex computation, using the input files identified by SHA-256 below. The two original programs
retain their original names. The solver-free program is a second
implementation by Codex. Both work from the same list of examples.

## Reproduction

Run these commands from the supplement directory containing `e8.log`,
`union_sat.py`, `e8_sat.py`, `requirements.txt` and the two check scripts
below. If the check scripts are in a subdirectory, prefix their names
with that directory. The programs use assertions. Do not pass -O.
With a fresh Python 3.12 virtual environment activated, use

```text
python -I -m pip install -r requirements.txt
python -I -m pip check
python -I -B union_sat.py
python -I -B e8_sat.py
python -I -B solver_free.py e8.log
python -I -B check_small.py
```

Only the two original SAT scripts require external packages. The two
new programs, `table.py` and `recheck.py` all use the standard library.
For the catalogue table use `python -I -B table.py PATH` where PATH is
the directory of the P1 v2 Lean sources. It is a different computation.

The SAT run used CPython 3.12.10 on Windows x86-64, a fresh virtual
environment, no local libs directory, and Glucose 4 via PySAT. The
following wheels were downloaded from PyPI, then installed offline
with `--no-index --find-links=wheels --only-binary=:all:`. The package
consistency check passed. Other platforms may need different wheels.

| Wheel | SHA-256 |
|---|---|
| python_sat-1.9.dev27-cp312-cp312-win_amd64.whl | 82fc03acc2fafc18a386c59e583c7d65aadc556b7483ca967ed77acf2854dc8d |
| six-1.17.0-py2.py3-none-any.whl | 4721f391ed90541fddacab5acf947aa0d3dc7d27b2e1e8eda2be8970586c3274 |

| Input | SHA-256 |
|---|---|
| e8.log | c38b687673f72bfe73fbee6bc2e47d7ad077efa70ad2d6d1320f211cb05c6a23 |
| union_sat.py | eb5555ddd8a80cadcdfc7c7f46d2b2ce066c0a27f607712da5dc9d28f0e898c3 |
| e8_sat.py | 6fd9839862bc8f0081ca44b28a3be56c72a3baf47b25097b4a9a84f9a92c212b |
| requirements.txt | d7dd83c6e5934d94c89d9f159d737e43ac7a0c393b278582130c79c90fa9d3bd |

## SAT checks

For membership of b in the union U of proper MIN subsets of D,
translate a private point of b to zero. Assign b the residue zero,
forbid zero at every other modulus and require at least one other
modulus to be omitted. Require coverage away from multiples of b.
Conversely, any resulting cover can be reduced to a minimal subcover
that still contains b, since no other row covers zero. In the CNF a
row variable implies its modulus is enabled. Enabled moduli with no
selected row can just be discarded.

For each prime p dividing L = lcm U, translate a target hole to zero.
Test whether a proper subset of U can leave zero and have every other
hole among selected multiples of L/p. Forbid residue zero at every
selected row. Search allowances in increasing size, counting zero.
The first feasible size equals the minimum actual number of holes, as
any smaller actual hole set would already have been tested. The SAT
search stops there, or exhausts all allowances when none is feasible.
It allows nonconsecutive shapes. The script also enumerates the source
assignments on D and computes the maximum number of distinct projected
holes of the restriction to U for each p.

The original scripts search for a sibling directory called `libs`
before importing PySAT. Keep this directory absent in the supplied
tree to use the packages installed in the virtual environment.

## Enumeration without a solver

The program `solver_free.py` takes only D from each input row for its
search. It recomputes U, L, prime powers, all compared source counts
and widths, and the feasible target minima. It compares with the
recorded outcomes after computing each example.

For each modulus, branch on omission or the choice of a residue. At
every step track the uncovered points and the points hit exactly once.
Reject choices that leave a selected row without a private point,
since later rows can never restore one. A branch with more holes than
the remaining total capacity plus the allowed final number of holes
cannot succeed.

Let P be the lcm of the moduli already selected. Translations by
multiples of P fix the partial assignment. At modulus m their orbits
are the classes modulo g = gcd(P,m). The final g residues modulo m
give exactly one representative each. Induction therefore gives one
representative per translation orbit, even along branches that omit
rows. The uncovered set is invariant under translation by P, so any
residue at m hits at most g/m of the uncovered points. If later rows
can account for at most t points including the permitted final holes,
the next selected class must hit one of the first t+1 uncovered points
whenever that many remain. These bounds justify the two extra pruning
rules.

First enumerate all minimal covers on subsets of D. The union of the
proper supports gives U. All covers on the full support yield the
source counts and the projections of the holes modulo the exact prime
powers in L. Next use all proper supports in U, permitting up to the
largest prime factor of L holes. For each p, test whether the nonempty
hole set fits in one fibre modulo L/p. The cap suffices because the
fibre has only p points. Restricting this search to assignments with
private points loses no hole shape. A row without a private point can
be deleted without changing the union, and this can be repeated until
every row has a private point. Distinct shapes are recorded up to
translation within a fibre.

The separate `check_small.py` test loops over every residue tuple
including omissions on five small inputs. It canonicalizes each tuple
under all translations, then matches the full list of irredundant
orbits against the pruned program in both modulus orders, for hole
limits 0, 1, 5 and the full period.

## Results

The accompanying text logs are the captured program outputs.

| Log | Result |
|---|---|
| [union.out](union.out) | 428 membership tests agreed with the 34 recorded unions. |
| [e8.out](e8.out) | All 34 source counts, all projected maxima and all target comparisons agreed. A second run of the same script produced identical output. |
| [solver_free.out](solver_free.out) | Enumeration reproduced the 428 membership decisions, the source counts and maxima, and all 98 set–prime comparisons. |
| [check_small.out](check_small.out) | 132,627 tuples across the five test families, with 876 irredundant orbits in total. Both orders and all four limits passed. |

The inputs comprise 27, 1, 2, 1 and 3 sets of sizes 12, 13, 14, 15
and 16 respectively. The enumeration found 7,392 translation orbits
of minimal assignments on full supports D. On proper supports it
found another 1,984 orbits, counted separately for each input D.
Of the 98 pairs (D,p), 54 admit no target in a single fibre. In each
of the other 44 the minimum target size is 2 and the maximum projected
source width is 1. No singleton target occurred.

## Scope

The sample tests a necessary consistency condition for the transfer
lemma. It supplies neither a classification of all possible inputs nor
a proof of the lemma. The computations are external to Lean. The SAT
runs do not export proof certificates. Their outputs are checked here
by finite enumeration using the same definitions and example list.
