from math import lcm,gcd
from pathlib import Path
import ast,re,time
from collections import Counter
from functools import lru_cache

def sources(D,U,L,parts):
    n=lcm(*D);F=(1<<n)-1
    choices=[];P=1
    for d in D:
        m=F//((1<<d)-1)
        choices.append([m<<a for a in range(gcd(P,d))])
        P=lcm(P,d)
    caps=[sum(n//d for d in D[i:]) for i in range(len(D)+1)]
    a=[0]*len(parts); seen=0
    def dfs(i,z,h,S):
        nonlocal seen
        if i==len(D):
            if z:return
            seen+=1
            H=[x for x in range(L) if h>>x&1]
            assert H
            for j,q in enumerate(parts):
                a[j]=max(a[j],len(set(x%q for x in H)))
            return
        if not len(D)-i<=z.bit_count()<=caps[i]:return
        for row in choices[i]:
            t=row&z
            if not t:continue
            R=[s&~row for s in S]
            if all(R):dfs(i+1,z^t,h&~row if D[i] in U else h,R+[t])
    dfs(0,F,F,[])
    return seen,a

from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).parent/"libs"))
from pysat.solvers import Solver
from pysat.card import CardEnc
@lru_cache(None)
def targets(U,p):
    N=lcm(*U)
    from itertools import count
    ids=count(1)
    on={d:next(ids) for d in U}
    row={(d,a):next(ids) for d in U for a in range(1,d)}
    hole=[next(ids) for x in range(N)]
    hi=next(ids)
    with Solver(name='g4') as S:
        S.add_clause([-on[d] for d in U])
        for d in U:
            B=[row[d,a] for a in range(1,d)]
            for b in B:S.add_clause([-b,on[d]])
            if len(B)>1:
                z=CardEnc.atmost(B,bound=1,top_id=hi)
                hi=z.nv
                S.append_formula(z.clauses)
        for x in range(1,N):
            S.add_clause([row[d,x%d] for d in U if x%d]+[hole[x]])
        for size in range(1,p+1):
            for others in combinations(range(1,p),size-1):
                allowed=set(j*(N//p) for j in others)
                if S.solve(assumptions=[-hole[x] for x in range(1,N) if x not in allowed]):
                    return size
    return None

tot=0; sizes=Counter();seenD=set();orig=Path(__file__).with_name("e8.log")
for line in orig.read_text().splitlines():
    if not line.startswith("k="):continue
    D=ast.literal_eval(re.search(r'D=(\(.*?\))',line)[1])
    B=ast.literal_eval(re.search(r'orphans=(\[.*?\])',line)[1])
    U=tuple(sorted(set(D)-set(B)))
    assert D not in seenD and len(U)==11 and B
    seenD.add(D);sizes[len(D)]+=1
    L=lcm(*U)
    rows=re.findall(r'p=(\d+): least .*?target (None|\d+), max #\(H mod (\d+)\) over (\d+) min assignments (\d+)',line)
    assert rows and int(re.search(r'L=(\d+)',line)[1])==L
    Q=[int(r[2]) for r in rows];assert __import__('math').prod(Q)==L
    for p,t,_,__,___ in rows:
        t=ast.literal_eval(t)
        assert targets(U,int(p))==t and t!=1
        tot+=int(t!=None)
    print("targets",len(seenD),flush=True)
    count,A=sources(D,U,L,Q)
    assert all(int(r[3])==count and int(r[4])==m and (r[1]=='None' or int(r[1])>m) for r,m in zip(rows,A))
    print("sources",len(seenD),count,A,flush=True)
assert sizes=={12:27,13:1,14:2,15:1,16:3} and tot==44
print("PASS",sizes,tot)
