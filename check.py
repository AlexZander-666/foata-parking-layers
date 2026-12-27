"""1-based external words; zero-based internal positions in Python.
Direct Foata on words, separate Foata on permutations; no parking run inside layers.
"""
from itertools import product, permutations
from collections import defaultdict
import sys

def park(a):
    free=list(range(1,len(a)+1)); out=[]
    for x in a:
        v=next((y for y in free if x<=y),None)
        if v is None: return None
        free.remove(v); out.append(v)
    return tuple(out)

def foata(a):
    out=[]
    for x in a:
        if out:
            le=out[-1]<=x
            starts=0; z=[]
            for i,y in enumerate(out):
                if (y<=x)==le:
                    z.extend([y]+out[starts:i]); starts=i+1
            assert starts==len(out)
            out=z
        out.append(x)
    return tuple(out)

def perm_foata(p):
    # Scan from the right, locate the previous separator and rotate each block.
    if len(p)<2: return p
    x=p[-1]; a=perm_foata(p[:-1]); right=len(a)-1; ans=(x,)
    while right>=0:
        left=right-1
        while left>=0 and (a[left]<x)!=(a[-1]<x): left-=1
        ans=(a[right],)+a[left+1:right]+ans
        right=left
    return ans

def inv(p):
    a=[0]*len(p)
    for i,y in enumerate(p,1): a[y-1]=i
    return tuple(a)

def rank(a,rev=False):
    return inv(tuple(sorted(range(1,len(a)+1),key=lambda i:(a[i-1],-i if rev else i))))

def intervals(s):
    at=inv(s)
    return tuple((1+max((v for v in range(1,h) if at[v-1]>i),default=0),h)
                 for i,h in enumerate(s,1))

def layer(p,pi,flip=''):
    c=inv(pi); q=perm_foata(p); rho=perm_foata(pi)
    old=intervals(inv(p) if flip=='old' else p)
    new=intervals(inv(q) if flip=='new' else q)
    B=[]
    for r,(i,j) in enumerate(zip(c,inv(rho))):
        l,h=old[i-1]; v,w=new[j-1]
        B.append((max(l,v),min(h,w),int(r>0 and c[r-1]>i)))
    return tuple(B)

def generate(pi,B):
    def rec(b):
        if len(b)==len(B):
            yield tuple(b[r-1] for r in pi); return
        l,h,d=B[len(b)]
        for x in range(max(l,b[-1]+d if b else 1),h+1): yield from rec(b+(x,))
    return rec(())

def count(B):
    n=len(B); a=[1]+[0]*n
    for l,h,d in B:
        s=0; new=[0]*(n+1)
        for x in range(1,n+1):
            s+=a[x-1]
            if l<=x<=h: new[x]=s+(1-d)*a[x]
        a=new
    return sum(a)

def feasible(B):
    g=0
    for l,h,d in B:
        g=max(l,g+d)
        if g>h:return False
    return True

def table(a):
    p=park(a); pi=rank(a); r=perm_foata(pi); q=perm_foata(p)
    t=tuple(inv(pi)[k-1] for k in r); b=layer(p,pi)
    print('a,p,pi,rho,q,t,F(a),spotF(a),[L,U,d_prev],count',a,p,pi,r,q,t,foata(a),park(foata(a)),b,count(b))

def test(n):
    R=range(1,n+1); pairs=defaultdict(set); pf=0; bad={}
    for a in product(R,repeat=n):
        p=park(a)
        if p is None:continue
        pf+=1; pi=rank(a); f=foata(a); q=foata(p); ok=park(f)==q
        if ok: pairs[p,pi].add(a)
        for rev in [False,True]:
            z=rank(a,rev); t=tuple(inv(z)[k-1] for k in perm_foata(z))
            fa=tuple(a[i-1] for i in t)
            if not rev:
                assert fa==f and rank(f)==perm_foata(pi)
                assert all(a[i-1]!=a[j-1] or t.index(i)<t.index(j) for i in R for j in R if i<j)
            elif fa!=f and ((park(fa)==q)!=ok):
                bad.setdefault('tie',(a,pi,z,f,fa,q,park(fa),ok))
        for flip in ['old','new']:
            if flip in bad: continue
            B=layer(p,pi,flip)
            if (a in generate(pi,B))!=ok:
                bad[flip]=(a,p,pi,q,layer(p,pi),B,ok)
    assert pf==(n+1)**(n-1)
    P=list(permutations(R)); empty_intersection=0; strict_loss=0; drop=0
    for p in P:
        assert perm_foata(p)==foata(p)
        for pi in P:
            B=layer(p,pi); seq=list(generate(pi,B)); r=pairs.get((p,pi),set())
            assert len(seq)==len(set(seq))==count(B)==len(r) and set(seq)==r and feasible(B)==bool(r),(p,pi,B,r,seq)
            empty_intersection+=any(l>h for l,h,d in B)
            loose=tuple((l,h,0) for l,h,d in B)
            strict_loss+=not seq and feasible(loose)
            drop+=int(p!=pi)*len(seq)
    print('n,words,PF,all layers,occupied,empty,empty-coordinate,strict-only-empty,commute,off-diagonal',
          n,n**n,pf,len(P)**2,len(pairs),len(P)**2-len(pairs),empty_intersection,strict_loss,sum(map(len,pairs.values())),drop)
    if n<=4: print('mutant witnesses',bad)
    if n==3: assert set(bad)=={'tie','old','new'}
if __name__=='__main__':
    for w in ['1','11','121','1211','231','312','314132']: table(tuple(map(int,w)))
    for n in range(1,int(sys.argv[1])+1):test(n)
