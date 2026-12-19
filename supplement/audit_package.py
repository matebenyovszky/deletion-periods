"""Verify the assembled P2 + P4 review files and the fresh 325-module run."""
from pathlib import Path
from hashlib import sha256
import re
import sys

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path(__file__).resolve().parent
lean = root / 'lean'
paper = root / 'paper'
log = (root/'combined-325.log').read_text(encoding="utf-8-sig")
assert 'version 4.33.1,' in log and 'sorryAx' not in log
assert log.splitlines()[-2:]==['SUMMARY modules=325 axiom_reports=861','PASS']
files={f.stem:f for f in lean.glob('*.lean')}
src=re.findall(r'^SOURCE (\w+) ([a-f0-9]{64})$',log,re.M)
assert len(files)==len(src)==325
assert dict(src)=={m:sha256(p.read_bytes()).hexdigest() for m,p in files.items()}
for action in ['Checking','replaying']:
    assert sorted(re.findall('^'+action+r' (\w+)$',log,re.M))==sorted(files)
reports=re.findall(r'depends on axioms: \[([^\]]*)\]',log)
none=log.count("does not depend on any axioms")
assert all(set(s.split(", "))<= {'propext','Classical.choice','Quot.sound'} for s in reports)
assert len(reports)+none==861==sum(f.read_text(encoding='utf-8-sig').count("#print axioms") for f in files.values())
for name in ['privateBound','properBound','sharp','histogramExact','sumHistogramExact']:
    assert re.search(r"\."+name+r"' depends on axioms:",log),name
for f in ['DeletionPeriod','DeletionSharp','Histogram','HistogramFinite','OddSpectrumPeak']:
    assert f in files
prior=(lean/'P1-inputs.sha256').read_text().splitlines()
assert len(prior)==111
for line in prior:
    digest,name=line.split()
    assert sha256((lean/name).read_bytes()).hexdigest()==digest
print("PASS 325 builds and replays, 861 axiom reports,",none,"axiom-free reports, 111 base files")
for path,marker in [('union.out','Union checks PASS 428'),('e8.out','PASS Counter('),
    ('solver_free.out','PASS 98 set-prime pairs, 44 minimum 2, 54 infeasible'),
    ('table.out','74672'),('recheck.out','261972'),('check_small.out','12672 tuples')]:
    assert marker in (paper/path).read_text(encoding='utf-8-sig'),path
assert len((paper/'e8.log').read_text().splitlines())==34
assert not (paper/'libs').exists()
for f in ['e8.log','requirements.txt','union_sat.py','e8_sat.py']:
    assert sha256((paper/f).read_bytes()).hexdigest() in (paper/'SAT-REPLAY.md').read_text(encoding='utf8')
print("PASS recorded sample and table outputs. See paper/REVIEW.md to rerun computations.")
manifest=(root/'SHA256SUMS').read_text().splitlines()
expected={}
for row in manifest:
    digest,name=row.split("  ",1)
    assert not Path(name).is_absolute() and ".." not in Path(name).parts and name not in expected
    expected[name]=digest
for n,h in expected.items():
    assert sha256((root/n).read_bytes()).hexdigest()==h,n
actual={f.relative_to(root).as_posix() for f in root.rglob('*') if f.is_file()}
assert actual==set(expected)|{'SHA256SUMS'},actual.symmetric_difference(set(expected)|{'SHA256SUMS'})
print("PASS",len(expected),"SHA-256 entries")
