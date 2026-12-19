"""Verify U independently. A row is in some proper MIN subset iff some
proper cover has a point private to that row. Translate this point to 0."""
from math import lcm
import ast,re,sys
from itertools import count
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent/"libs"))
from pysat.solvers import Solver
from pysat.card import CardEnc
def belongs(D,b):
    I=[d for d in D if d!=b]
    ids=count(1)
    on={d:next(ids) for d in I}
    row={(d,a):next(ids) for d in I for a in range(1,d)}
    hi=next(ids)
    with Solver(name='g4') as S:
        S.add_clause([-on[d] for d in I])
        for d in I:
            lits=[row[d,a] for a in range(1,d)]
            for v in lits:S.add_clause([-v,on[d]])
            if len(lits)>1:
                z=CardEnc.atmost(lits,bound=1,top_id=hi)
                hi=z.nv
                S.append_formula(z.clauses)
        for x in range(1,lcm(*D)):
            if x%b:S.add_clause([row[d,x%d] for d in I if x%d])
        return S.solve()
n=0
for j,line in enumerate(Path(__file__).with_name("e8.log").read_text().splitlines()):
    if not line.startswith("k="):continue
    D=ast.literal_eval(re.search(r'D=(\(.*?\))',line)[1])
    B=ast.literal_eval(re.search(r'orphans=(\[.*?\])',line)[1])
    missing=[d for d in D if not belongs(D,d)]
    assert missing==B,(j,missing,B)
    n+=len(D)
    print(j+1,n,flush=True)
print('Union checks PASS',n)
