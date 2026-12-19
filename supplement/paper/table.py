"""Reproduce the counts from the public P1 v2 Lean inputs. No solver."""
from math import gcd,lcm
from collections import Counter
import re,sys
from pathlib import Path
assert __debug__
root=Path(sys.argv[1])
s=(root/"AuditGraph.lean").read_text(encoding="utf-8-sig")
def parse(x):return frozenset(map(int,x.split(',')))
def grab(key):
    return [parse(x) for x in re.findall(r'\{([\d,]+)\}',s.split('def '+key+' :')[1].split('def ')[0])]
starts,keep,pos,neg=map(grab,["starts","keep","posList","negList"])
assert (len(starts),len(keep),len(pos),len(neg))==(58,79,32,42)
def graph(b):
    begin=[t for t in starts if len(t)<=b]
    todo=begin.copy()
    seen=set();ok=set();counts=Counter()
    while todo:
        t=todo.pop()
        if t in seen:continue
        seen.add(t)
        if b==10 and any(u<t for u in pos[:26]):counts["large"]+=1
        elif b==10 and t in pos[26:]:counts["eleven"]+=1
        elif t not in keep:
            if b==10:assert any(u<=t for u in neg)
            else:assert private(t,2,1,1)==0
            counts["dead"]+=1
        else:
            ok.add(t)
            todo.extend(u|t for u in begin)
    return (len(begin),len(seen),counts["large"],counts["eleven"],counts["dead"],len(ok)),ok
def private(T,p,e,q):
    N=lcm(*T)
    full=(1<<N)-1
    choices=[];P=1
    for m in sorted(T):
        row=full//((1<<m)-1)
        choices.append([row<<a for a in range(gcd(P,m))])
        P=lcm(P,m)
    def visit(i,h,pr):
        if i==len(T):
            if not h:
                assert len(T)<=10 and q>1
                return 0
            if q>1:
                residues=0;z=h
                while z and residues.bit_count()<q:
                    v=z&-z;z-=v
                    residues|=1<<((v.bit_length()-1)%(p**e))
                assert residues.bit_count()>=q
            return 1
        c=0
        for row in choices[i]:
            if not row&h:continue
            R=[x&~row for x in pr]
            if all(R):c+=visit(i+1,h&~row,R+[h&row])
        return c
    return visit(0,full,[])
src={}
for p in root.glob("AuditSource*.lean"):
    for T,a,e,q in re.findall(r' : Projects \{([\d,]+)\} (\d+) (\d+) (\d+) :=',p.read_text(encoding="utf-8-sig")):
        src[parse(T)]=int(a),int(e),int(q)
print('projections',len(src),flush=True)
for b,expected in [(9,(5,12,0,0,7,5)),(10,(58,474,168,6,221,79))]:
    rec,ok=graph(b)
    print(b,rec,flush=True)
    assert rec==expected
    counts=Counter(src[t] for t in ok if t in src)
    total=sum(private(t,*src[t]) for t in ok if t in src)
    print(b,'singletons',len(ok)-sum(counts.values()),counts,'assignments',total,flush=True)
    assert total==(1728 if b==9 else 74672)
    assert (counts=={(3,2,3):3} if b==9 else counts=={(2,3,2):6,(3,2,2):4,(3,2,3):28})
print("PASS")
