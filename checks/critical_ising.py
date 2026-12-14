"""Finite checks of the identities in the degree-independent Ising proof.

Standard library only, Python 3.9 or newer. The 'large' switch stresses the
rotation averaging where some individual terms in the bound can be negative.
No random sampling is used in the counting theorem. Test cases use a fixed seed.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from random import Random
import sys

stats = Counter()
rng = Random(20261215)
K, rho = Q(100,99), Q(3,2)

class Graph:
    def __init__(self, n, delta, edges, r):
        self.n, self.delta, self.edges, self.d = n, delta, edges, delta-1
        self.r = tuple(map(Q,r))
        self.N, self.m = n*delta, len(edges)
        self.slots = [[] for _ in range(n)]
        self.labels, self.mate = {}, {}
        for e,(x,y) in enumerate(edges):
            j=x*delta+len(self.slots[x])
            h=y*delta+len(self.slots[y])
            self.slots[x].append(j)
            self.slots[y].append(h)
            self.labels[j]=self.labels[h]=e
            self.mate[j],self.mate[h]=h,j
        for v,S in enumerate(self.slots):
            assert len(S) <= delta
            for i in range(len(S), delta):
                j=v*delta+i
                self.labels[j]=self.m+j
                S.append(j)

    @lru_cache(None)
    def corr(self, mask, plus):
        """Enumerate configurations directly. The first spin is fixed by symmetry."""
        C=[[0]*self.n for _ in range(self.n)]
        z=0
        act=[(x,y,1 if plus else self.r[e]) for e,(x,y) in enumerate(self.edges) if mask>>e&1]
        for vals in product([-1,1], repeat=self.n-1):
            s=(1,)+vals
            mass=1
            for x,y,r in act:
                mass*=self.d+r*s[x]*s[y]
            z+=mass
            for i,j in product(range(self.n), repeat=2):
                C[i][j]+=mass*s[i]*s[j]
        assert z>0
        return tuple(tuple(Q(x,z) for x in row) for row in C), Q(z, self.d**len(act))

    def vec(self,v,P,mask,plus):
        assert all((j//self.delta)==v and not (mask>>self.labels[j]&1) for j in P)
        k=self.delta-len(P)
        c=self.corr(mask,plus)[0][v]
        x={j:c[j//self.delta]/k for j in self.labels if j not in P and not(mask>>self.labels[j]&1)}
        assert sum(map(abs,x.values()))<=1
        return x

    def scan(self,v,P,j,mask):
        i=len(P)
        k=self.delta-i
        e=self.labels[j]
        off=mask&~(1<<e)
        mass=lambda x:sum(map(abs,x.values()))
        for plus in (True,False):
            F=self.vec(v,P,mask,plus)
            G=self.vec(v,P|{j},off,plus) if k>1 else {}
            B_G=mass(G)
            if off==mask:
                H={j:Q(1)}
                B_H=Q(1)
                p=Q(0)
                stats['frozen']+=1
            else:
                h=self.mate[j]
                y=h//self.delta
                r=1 if plus else self.r[e]
                p=self.corr(off,plus)[0][v][y]*r/self.d
                H=self.vec(y,{h},off,plus)
                B_H=mass(H)
                if k>1:
                    assert G.pop(h)*r*(k-1)/self.d == p
                else:
                    assert p==0
                assert sum(H.pop(l) for l in P|{j})*r/(1+i)==p
                H={l:r*x for l,x in H.items()}
                stats['active']+=1
            for l in F.keys()|G.keys()|H.keys():
                assert k*(1+p)*F.get(l,0)==(k-1)*G.get(l,0)+H.get(l,0)
            if plus:
                a=p
                A=1/(1-rho*a)
                assert (k-1)*B_G+B_H==k*(1+a)*mass(F)+(self.d+i+1)*a
                V=K-mass(F)
                nextV=K-B_H
                assert V-A*((k-1)*(K-B_G)+K-B_H)/k >= A*(2*Q(i,k)-Q(17,33))*a
            else:
                assert abs(p)<=a
                assert (1-abs(p))**3*A**2>=1
        return a,A,V,nextV

    def block(self,v,s,mask):
        d=self.d
        avail=[j for j in self.slots[v] if j!=s]
        rng.shuffle(avail)
        clean=mask
        for j in avail:
            clean&=~(1<<self.labels[j])
        c0=self.corr(clean,True)[0]
        avg=Q(0)
        slack=Q(0)
        for u in range(2*d):
            order=avail[u%d:]+avail[:u%d]
            if u>=d: order.reverse()
            P={s}
            off=mask
            T=Q(1)
            val=Q(0)
            low=Q(0)
            for i,j in enumerate(order,1):
                e=self.labels[j]
                a,A,V,nextV=self.scan(v,P,j,off)
                if i==1:
                    v0=V
                w=Q(0)
                if off>>e&1:
                    y=self.mate[j]//self.delta
                    w=sum((c0[y][self.mate[g]//self.delta]/(d*d) for g in order[i:] if off>>self.labels[g]&1),Q(0))
                assert 5*w/8<=a<=w<=Q(d-i,d*d)<=Q(1,d+1)
                T*=A
                val+=T*nextV/d
                c=2*i-Q(17*(d+1-i),33)
                ref=(5*c/8-max(0,Q(d+1,4)-i))*w
                assert T*c*a>=ref
                low+=ref/d
                if low<0:
                    stats['negative partial lower bounds']+=1
                P.add(j)
                off&=~(1<<e)
            assert v0-val>=low
            slack+=low
            avg+=val/(2*d)
        assert slack>=0 and avg<=v0
        stats['blocks']+=1

    def ratio(self,mask):
        for e,(x,y) in enumerate(self.edges):
            if mask>>e&1:
                off=mask&~(1<<e)
                s=next(j for j in self.slots[x] if self.labels[j]==e)
                F=self.vec(x,{s},off,False)
                assert 1+self.r[e]*F[self.mate[s]]==self.corr(mask,False)[1]/self.corr(off,False)[1]
                stats['ratios']+=1

def check_tail(G, v0, s0, depth):
    """Count all live paths on a padded graph by DP on actual frozen-edge sets."""
    from collections import defaultdict
    d=G.d
    den=1
    active={(v0,s0,1<<G.labels[s0]):1}
    for t in range(1,depth+1):
        out=defaultdict(int)
        for (v,s,frozen),count in active.items():
            a=[g for g in G.slots[v] if g!=s]
            for direction in [1,-1]:
                for begin in range(d):
                    seen=frozen
                    for offset in range(d):
                        j=a[(begin+direction*offset)%d]
                        bit=1<<G.labels[j]
                        if j in G.mate and not (seen&bit):
                            h=G.mate[j]
                            out[h//G.delta,h,seen|bit]+=count
                        seen|=bit
        active=out
        den*=2*d*d
        assert sum(active.values())*(1<<max(0,t-G.n))<=den
        stats['depths']+=1
        if t>G.n and active: stats['live past n']+=1

def check_parameters():
    assert 161**2<4*679*10
    for d in range(2,512):
        D=d+1
        c=lambda i:Q(83*i-17*D,33)
        for i in range(1,d+1):
            if c(i)<0:
                assert c(i)/(1-Q(3*i,2*D))>=5*c(i)/8-max(0,Q(D,4)-i)
            stats['position inequalities']+=1
        # Two uniform marginals suffice. Check the midpoint estimate from §3.
        for t in (Q(D,2), Q(D,4)):
            loss=sum((max(Q(0),t-i) for i in range(1,d+1)),Q(0))
            assert 2*loss<=(t-Q(1,2))**2
            stats['midpoint sums']+=1
        # Also check the exact mean for each possible distance in a cycle.
        for b in range(1,d//2+1):
            earlier=Q(b*(b+1)+(d-b)*(d-b+1),2*d)
            assert 5*c(earlier)/8>=Q(25*D,352)>Q(d,16)
            stats['cyclic pairs']+=1
    for n in (1,2,3,10,1000,10**7):
        for u0 in (Q(1,3),Q(1,23),Q(1,2**93)):
            u=u0/(16*(n*(n-1)//2+1))
            T=n+3*((32*u.denominator-1)//u.numerator).bit_length()
            assert Q(100**2,2**(T-n))<=u**3
            N=n*max(n-1,3)
            L=T*max(n-2,2)
            M=1
            while True:
                h=1+(16*max(n-2,2)*M-1).bit_length()
                if Q(4*h*h*N,M)<=Q(1,4)*(u/(32*L))**3: break
                M*=2
            assert 2*100**2*L**3*(u/(32*L))**3<=u**3
            stats['precision']+=1

def run():
    check_parameters()
    for n,D in [(3,3),(4,3),(4,4),(5,4),(5,5),(6,5)]:
        E=list(combinations(range(n),2))
        G=Graph(n,D,E,[1]*len(E))
        for s in G.slots[0][:2]:
            check_tail(G,0,s,len(E)+1)
    for n,D in [(3,3),(4,3),(5,4),(5,5),(6,6)]:
        E=list(combinations(range(n),2))
        for b in range(5):
            r=([1]*len(E) if b==0 else [-1]*len(E) if b==1 else
               [rng.choice([1,-1,0,Q(1,3),Q(-3,4)]) for _ in E])
            G=Graph(n,D,E,r)
            masks=list(range(1<<len(E))) if n<=4 else [(1<<len(E))-1]+[rng.randrange(1<<len(E)) for _ in range(12)]
            for mask in masks:
                G.ratio(mask)
                v=rng.randrange(n)
                s=rng.choice(G.slots[v])
                G.block(v,s,mask&~(1<<G.labels[s]))
            G.corr.cache_clear()
    if '--large' in sys.argv:
        for D in [16,24,30]:
            G=Graph(3,D,[(0,1),(0,2),(1,2)],[1,-1,1])
            G.block(0,G.slots[0][-1],7)
            G.corr.cache_clear()
    print('OK',dict(stats))

if __name__=='__main__':
    run()
