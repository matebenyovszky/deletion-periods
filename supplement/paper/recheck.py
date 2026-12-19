"""Independent arithmetic and sample checks for the merged draft. Python 3.11+."""
from math import gcd,lcm
from collections import Counter
import ast,re,sys
from pathlib import Path
from itertools import product,combinations

def minimal(D,A):
    n=lcm(*D)
    assert len(D)==len(A)==len(set(D))
    single=set()
    for x in range(n):
        hits=[d for d,a in zip(D,A) if x%d==a%d]
        assert hits
        if len(hits)==1:single.add(hits[0])
    assert len(single)==len(D)

def examples():
    T=[2,4,3,9,18,36,16,24,48]
    minimal(T,[0,1,0,1,7,31,3,23,11])
    minimal(T+[144,72,32,288],[0,1,3,5,13,35,3,7,11,43,47,11,91])
    D=[2,3,5,6,9,10,15,20,36,45,60,90]
    minimal(D,[0,0,0,1,2,1,2,3,5,8,59,89])
    minimal([d for d in D if d!=36],[0,0,0,1,2,1,2,3,14,53,89])
    for mod,res,pts in [
        (D,[0,0,0,1,2,1,2,3,5,8,59,89],[4,9,35,7,29,71,17,23,113,53,59,89]),
        ([d for d in D if d!=36],[0,0,0,1,2,1,2,3,14,53,89],[4,9,5,7,29,41,17,23,59,53,89])]:
        for m,x in zip(mod,pts):
            assert [d for d,b in zip(mod,res) if x%d==b%d]==[m]
    A=[2,3,8,9,12,16,18,24,36,72,144]
    for v in [[0,0,1,1,11,3,7,5,13,31,139],[0,0,1,1,11,None,7,5,31,13,None],[0,1,3,5,9,15,17,15,29,None,119]]:
        minimal([d for d,a in zip(A,v) if a!=None],[a for a in v if a!=None])
    T=[2,3,4,8,9,18,32,36,48,96]
    minimal(T,[0,0,1,3,1,7,7,31,47,23])
    minimal(T+[72,144,288],[0,0,1,3,1,5,7,7,31,23,47,143,247])
    assert lcm(*T)==288
    print("Nine assignments PASS")

def check_split():
    # Exhaust all subsets of several test families. Dynamic programming counts
    # coverability up to inclusion, with a separate private-point DFS for MIN.
    def states(D):
        D=sorted(D); n=lcm(*D)
        full=(1<<n)-1
        tail=[sum(n//d for d in D[i:]) for i in range(len(D)+1)]
        def search(i,p,u,private):
            if u==full:return (True,i==len(D) and all(private))
            if n-u.bit_count()>tail[i]:return False,False
            d=D[i]
            C=False
            for b in range(gcd(p,d)):
                v=(full//((1<<d)-1))<<b
                c,m=search(i+1,lcm(p,d),u|v,[x&~v for x in private]+[v&~u])
                if m:return True,True
                C|=c
            return C,False
        return search(0,1,0,[])
    count=0
    for D,e in [({2,3,4,6,12},12),({2,3,4,6,12,20},20),({2,3,4,6,12,15},12),({2,3,4,6,12,5},12)]:
        N=lcm(*D); assert (N//e)%2
        B={2*(e&-e),2*e}
        base=D-{e}
        for size in range(len(base)+1):
            for R in combinations(base,size):
                S=set(R)
                c,m=states(S)
                ce,me=states(S|{e})
                for b in [set(),{min(B)},{max(B)},B]:
                    assert states(S|b)==(ce if b==B else c,me if b==B else m and not b)
                    count+=1
    print("Split subsets PASS",count)

def hist(limit):
    total=0
    for a in range(2,limit-2):
        k=a+3; M=3<<a
        observed=Counter()
        for w in range(1<<a):
            if w.bit_count()<2:continue
            W=[i for i in range(a) if w>>i&1]
            D={3<<i for i in W}|{M}|{1<<i for i in range(1,a+1) if i not in W[2:]}
            assert len(D)==k and max(D)==M
            z=sum(M//d for d in D)-M
            assert z%2==0
            b=1+z//2
            pure={1<<i for i in range(1,a+1)}|{M}
            if b==3:assert D==pure|{M//4,M//2}
            if b==3<<(a-2):assert D==pure|{3,6}
            observed[b]+=1
        prediction=Counter({(1<<x)+1:1 for x in range(1,a)})
        for y in range(1,a-1):
            for x in range(y+1,a):
                prediction.update(range((1<<x)-(1<<y)+2,(1<<x)+(1<<y)+1,2))
        assert prediction==observed
        assert min(observed)==3 and max(observed)==3<<(a-2)
        T=a-2
        H=Counter(observed.values())
        if T>=2:
            assert H=={1:a+(1<<(T-2)),T:3,**{j:5<<(T-j-1) for j in range(2,T)}}
            assert {b for b,m in observed.items() if m==T}=={(1<<T)+2,2<<T,(2<<T)+2}
        else:assert H=={1:1 if T==0 else 4}
        assert sum(observed.values())==(1<<a)-a-1
        total+=sum(observed.values())
    print("Classified sets and histograms PASS",total)

if __name__=="__main__":
    examples()
    check_split()
    hist(20)
