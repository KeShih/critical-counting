# Brute-force check of paper eq. (2): |[z^k] B_H(x)| <= 3d(1-1/d)^(k-1)
# H = induced residual of the port-expanded graph; Z_H(z) = sum over even edge sets F of z^{#cycles} prod w_e
import itertools, random, sys
from fractions import Fraction as Fr

def expand(n, edges, Delta, rng):
    # ports (v,i), i<Delta; internal edges (v,i)-(v,i+1) weight 1; external edges on distinct ports
    E = []
    for v in range(n):
        for i in range(Delta-1):
            E.append(((v,i),(v,i+1),Fr(1)))
    slots = {v: rng.sample(range(Delta), Delta) for v in range(n)}
    used = {v: 0 for v in range(n)}
    d = Delta-1
    for (u,v) in edges:
        pu = slots[u][used[u]]; used[u]+=1
        pv = slots[v][used[v]]; used[v]+=1
        E.append(((u,pu),(v,pv),Fr(1,d)))
    V = [(v,i) for v in range(n) for i in range(Delta)]
    return V, E

def Zpoly(Vs, E, K):
    Vs = set(Vs)
    Es = [e for e in E if e[0] in Vs and e[1] in Vs]
    # enumerate even subgraphs via cycle space: brute force over subsets (small)
    coeffs = [Fr(0)]*(K+1)
    m = len(Es)
    for mask in range(1<<m):
        deg = {}
        w = Fr(1); F=[]
        for j in range(m):
            if mask>>j & 1:
                a,b,t = Es[j]; deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1; w*=t; F.append((a,b))
        if any(x%2 for x in deg.values()): continue
        # components = cycles (subcubic => degrees 0/2)
        parent = {}
        def f(x):
            while parent[x]!=x:
                parent[x]=parent[parent[x]]; x=parent[x]
            return x
        for x in deg: parent[x]=x
        for a,b in F:
            ra,rb=f(a),f(b)
            if ra!=rb: parent[ra]=rb
        c = len({f(x) for x in deg})
        if c<=K: coeffs[c]+=w
    return coeffs

def series_div(a, b, K):
    # a/b with b[0]=1
    q=[Fr(0)]*(K+1)
    for k in range(K+1):
        s=a[k]-sum(q[j]*b[k-j] for j in range(k))
        q[k]=s/b[0]
    return q

def check(n, edges, Delta, K, seed):
    rng=random.Random(seed)
    V,E=expand(n,edges,Delta,rng)
    d=Delta-1
    worst=0
    # residuals: random subsets + full
    subsets=[V]+[ [v for v in V if rng.random()<0.85] for _ in range(3)]
    for Hs in subsets:
        ZH=Zpoly(Hs,E,K)
        for x in Hs[:: max(1,len(Hs)//4)]:
            Zx=Zpoly([v for v in Hs if v!=x],E,K)
            B=series_div(ZH,Zx,K); B[0]-=1
            for k in range(1,K+1):
                bound=3*d*(1-Fr(1,d))**(k-1)
                r=abs(B[k])/bound
                if r>worst: worst=r; wk=(k,float(B[k]),float(bound))
    return worst, wk

graphs = {
 'K4': (4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
 'K33': (6,[(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]),
 'prism': (6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]),
}
for name,(n,ed) in graphs.items():
    for seed in range(2):
        w,wk=check(n,ed,3,8,seed)
        print(name,seed,'max ratio |coef|/bound =',round(float(w),4),'at k,coef,bound',wk, flush=True)
