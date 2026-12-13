"""Reference simulator for the optional rank-sensitive and weighted variants.

Uses full basis lists, sequential greedy, and brute force on small examples as
independent checks. These are NOT implementations of the parallel primitives.
Run Python 3.10+ with "python3 prices.py" and assertions enabled.
"""
import itertools as it
import random
import heapq
from collections import Counter
import sys
if not __debug__:
    raise RuntimeError('Keep assertions enabled.')
R=random.Random(245055)
stats=Counter()

def bv(mask):
    while mask:
        i=mask&-mask
        yield i.bit_length()-1
        mask-=i

def bit(i):
    return 1<<i

def total(v,b):
    return sum(v[i] for i in bv(b))

def subsets(universe):
    b=universe
    while b:
        yield b
        b=(b-1)&universe
    yield 0

def rndvec(n,d):
    return [R.randrange(d) for _ in range(n)]

def binary(cols, b):
    piv={}
    for i in bv(b):
        z=cols[i]
        while z and z.bit_length() in piv:
            z^=piv[z.bit_length()]
        if z==0: return False
        piv[z.bit_length()]=z
    return True

def random_indep(n):
    # Linear, partition, nested, sparse paving and direct-sum variants.
    typ=R.randrange(6)
    if typ==0:
        v=rndvec(n,2**R.randint(1,n))
        return lambda b: binary(v,b)
    if typ==1:
        r=R.randint(1,n)
        c=list(range(n)); R.shuffle(c)
        h=R.randrange(n)
        return lambda b: b.bit_count()<r or (b.bit_count()==r and total(c,b)%n!=h)
    if typ==2:
        d=R.randint(1,n)
        ids=rndvec(n,d)
        cap=[R.randint(1,2) for _ in range(d)]
        return lambda b: all(u<=cap[g] for g,u in Counter(ids[i] for i in bv(b)).items())
    if typ==3:
        perm=list(range(n)); R.shuffle(perm)
        p=rndvec(n,2)
        masks=[sum(bit(x) for x in perm[:j]) for j in range(1,n+1)]
        cap=[sum(p[:j]) for j in range(1,n+1)]
        return lambda b: all((b&m).bit_count()<=q for m,q in zip(masks,cap))
    if typ==4 and n>2:
        j=R.randint(1,n-1)
        l,h=random_indep(j),random_indep(n-j)
        return lambda b: l(b&((1<<j)-1)) and h(b>>j)
    r=R.randint(1,n)
    return lambda b:b.bit_count()<=r

class Face:
    def __init__(self,bases,w):
        vals=[total(w,b) for b in bases]
        self.val=max(vals)
        self.bs=[b for b,v in zip(bases,vals) if v==self.val]
        self.ind={s for b in self.bs for s in subsets(b)}

    def extend(self,B,S=0):
        assert S in self.ind and (S&B)==S
        cand=list(bv(B&~S));R.shuffle(cand)
        for e in cand:
            if S|bit(e) in self.ind:S|=bit(e)
        return S

def exswap(B,e,f):
    return (B&~bit(f))|bit(e)

def bids(b0,q,sig):
    return [w+u+int(bool(sig&bit(i))) for i,(w,u) in enumerate(zip(b0,q))]

def induce(N,B,b0,q,sig,H):
    # Off B choose the largest capped price compatible with B.
    b=bids(b0,q,sig)
    q=q.copy()
    for e in range(len(q)):
        if B&bit(e):continue
        q[e]=min([H]+[b[f]-b0[e] for f in bv(B) if exswap(B,e,f) in N])
    assert min(q)>=0 and max(q)<=H
    return q

def one_price_stage(M,N,Z,a0,b0,H,limit=100000):
    # M,N are all bases after truncation and padding, containing common Z.
    n=len(a0); r=Z.bit_count(); E=(1<<n)-1
    f0=Face(M,a0); g0=Face(N,b0)
    w=[x+y for x,y in zip(a0,b0)]
    budget=f0.val+g0.val-total(w,Z)
    assert budget<=3*r
    B=R.choice(g0.bs); q=[0]*n; sig=0
    q=induce(N,B,b0,q,sig,H)
    a=[x-y for x,y in zip(a0,q)]; b=bids(b0,q,sig)
    F,G=Face(M,a), Face(N,b)
    S=F.extend(B); initial=G.val-F.val
    for t in range(limit):
        assert sig&~S==0 and S&~B==0 and B in G.bs
        assert S in F.ind and F.extend(B,S)==S
        assert total(q,B&~S)==0
        assert all(w[i]<=a[i]+b[i]<=w[i]+1 for i in range(n))
        k=r-S.bit_count()
        C=sum(bit(i) for i in bv(E&~B) if q[i]==H)
        for A in F.bs:
            if S&~A: continue
            assert A&B==S
            assert total(q,A&~B)<=budget+r and (A&C).bit_count()*H<=budget+r
        assert G.val-F.val-initial<=(2*H+1)*r
        if k==0 or k*H<=8*r:
            stats['returned_stages']+=1
            return R.choice([A for A in F.bs if not (S&~A)]),B,a,b
        P=E&~(B|C); cand=list(bv(P));R.shuffle(cand)
        Y=0
        for e in cand:
            V=Y|bit(e)
            if V|S in F.ind and V in G.ind:Y=V
        assert Y.bit_count()<=k
        newB=G.extend(B|Y,Y)
        assert newB in G.bs
        newSig=(sig&newB)|Y
        newQ=induce(N,newB,b0,q,newSig,H)
        newA=[x-y for x,y in zip(a0,newQ)]
        newBids=bids(b0,newQ,newSig)
        nf,ng=Face(M,newA),Face(N,newBids)
        assert newB in ng.bs
        assert all(x>=y for x,y in zip(newQ,q))
        assert ng.val==G.val+Y.bit_count()
        Q=sum(bit(i) for i in range(n) if q[i]==newQ[i])
        assert (S&newB|Y) in nf.ind
        for e in bv(P&~Y):
            if Y|bit(e) not in G.ind: assert newQ[e]>q[e]
            if Q&bit(e):assert S|Y|bit(e) not in F.ind
        rq=max((A&Q).bit_count() for A in F.bs)
        assert (rq-S.bit_count()-Y.bit_count())*H<=budget+r
        assert F.val-nf.val>=r-rq
        assert ((ng.val-G.val)+(F.val-nf.val)-k)*H>=-(budget+r)
        S2=nf.extend(newB,(S&newB)|Y)
        assert S2.bit_count()>=S.bit_count()
        stats['proposal_steps']+=1
        stats['multiple_proposals']+=Y.bit_count()>1
        stats['old_optimal_face_blocked']+=Y==0
        stats['capped_elements']+=C.bit_count()
        stats['seller_blocks']+=sum(Y|bit(e) not in G.ind for e in bv(P&~Y))
        B,q,sig,S,a,b,F,G=newB,newQ,newSig,S2,newA,newBids,nf,ng
    raise AssertionError('No termination')

def complete(M,N,A,B,a,b):
    n=len(a); E=(1<<n)-1
    while A!=B:
        g=[[] for _ in range(n)]
        for i in bv(A):
            for j in bv(E&~A):
                if exswap(A,j,i) in M:g[i].append((j,a[i]-a[j],1))
        for i in bv(E&~B):
            for j in bv(B):
                if exswap(B,i,j) in N:g[i].append((j,b[j]-b[i],2))
        dist=[(float('inf'),0)]*n
        pred=[None]*n
        heap=[]
        for i in bv(A&~B):
            dist[i]=(0,0); heapq.heappush(heap,(0,0,i))
        while heap:
            d,h,i=heapq.heappop(heap)
            if (d,h)!=dist[i]:continue
            for j,x,m in g[i]:
                assert x>=0
                if (d+x,h+1)<dist[j]:
                    dist[j]=(d+x,h+1); pred[j]=(i,m)
                    heapq.heappush(heap,(d+x,h+1,j))
        j=min(bv(B&~A),key=lambda j:dist[j])
        L,h=dist[j]; assert L<float('inf')
        shift=[min(x,L) for x,_ in dist]
        a=[x+d for x,d in zip(a,shift)]
        b=[x-d for x,d in zip(b,shift)]
        F,G=Face(M,a),Face(N,b)
        assert A in F.bs and B in G.bs
        k=(A&~B).bit_count()
        while pred[j] is not None:
            i,m=pred[j]
            if m==1:A^=bit(i)|bit(j)
            else:B^=bit(i)|bit(j)
            j=i
        assert A in F.bs and B in G.bs and (A&~B).bit_count()==k-1
        stats['weighted_paths']+=1
        stats['paths_length_at_least_three']+=h>=3
    return A,a,b

def trial(n):
    E=(1<<n)-1
    m,nn=random_indep(n),random_indep(n)
    left=set(s for s in range(E+1) if m(s))
    right=set(s for s in range(E+1) if nn(s))
    best=max(s.bit_count() for s in left&right)
    if best==0:
        stats['rank_zero']+=1
        return
    r=R.randint(1,best) if R.randrange(3)==0 else best
    M={s for s in left if s.bit_count()==r}
    N={s for s in right if s.bit_count()==r}
    Z=R.choice(list(M&N))
    orig=rndvec(n,32)
    target=[v*(1<<r.bit_length()) for v in orig]
    a=[0]*n; b=[0]*n
    for j in reversed(range(max(target).bit_length())):
        w=[x>>j for x in target]
        a0=[2*x for x in a]
        b0=[x-y for x,y in zip(w,a0)]
        H=R.choice([2,9,17,24,64,8*r+1])
        A,B,a,b=one_price_stage(M,N,Z,a0,b0,H)
        Z,a,b=complete(M,N,A,B,a,b)
        assert Z in M&N
        assert all(x<=u+v<=x+1 for x,u,v in zip(w,a,b))
    assert total(orig,Z)==max(total(orig,z) for z in M&N)
    stats['optimal']+=1

if __name__=='__main__':
    trials=int(sys.argv[1]) if len(sys.argv)>1 else 3000
    for run in range(trials):
        trial(R.randint(3,10))
    print('PASS',trials,'instances',dict(stats))
