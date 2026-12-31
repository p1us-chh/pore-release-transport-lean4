"""Independent integer tree census and rational checks from full mobile/bound equations."""
import networkx as nx
import sympy as s
from random import Random
from itertools import combinations

Q=s.Rational

def census(limit=14):
    # The initial zero records the single-vertex convention (no leaf edges).
    extrema=[0]
    low=[0]
    equality=[]
    seen=0
    for n in range(2,limit+1):
        totals=ties=0
        top=bottom=None
        for g in nx.nonisomorphic_trees(n):
            seen+=1
            totals+=1
            H=dict(nx.all_pairs_shortest_path_length(g))
            D=[sum(H[i].values()) for i in range(n)]
            W=sum(D)//2
            leaves=[v for v in range(n) if g.degree[v]==1]
            short=min(D[v] for v in leaves)
            G=[4*W-n*D[v]-n*(n-1) for v in leaves]
            top=max(G) if top is None else min(top,max(G))
            bottom=min(G) if bottom is None else min(bottom,min(G))
            centers=[v for v in range(n) if g.degree[v]>2]
            sharp=not centers or len(centers)==1 and len({H[centers[0]][v] for v in leaves})==1
            diff=3*W-n*(n-1)-(n-1)*short
            assert diff>=0 and (diff==0)==sharp
            assert (n-1)*(max(G)-n)-(n-4)*W==n*diff
            ties+=int(sharp)
            star=max(dict(g.degree).values())==n-1
            assert (W==(n-1)**2)==star
            if n>=5: assert (max(G)==(n-2)**2)==star
            if n<=10:
                T=[[ (n*H[i][j]+D[j]-D[i])//2 for j in range(n)] for i in range(n)]
                S=[sum(T[i][j]*(n*T[i][j]+n*D[j]-W) for j in range(n)) for i in range(n)]
                assert all(S[v]-S[next(iter(g[v]))]==n*d for v,d in zip(leaves,G))
                assert max(S)-min(S)>=n*(n-2)**2
                if n>=5:assert (max(S)-min(S)==n*(n-2)**2)==star
        assert top==(n-2)**2
        extrema.append(top)
        low.append(bottom)
        equality.append(ties)
    print('Nonisomorphic trees of orders 2 through',limit,seen)
    print('Smallest maximum leaf gain, starting at 1',extrema)
    print('Smallest individual leaf gain, starting at 1',low)
    print('Equality counts in the transmission bound, starting at 2',equality)

def generator(g,loads,beta):
    # The two-state model is solved BEFORE eliminating the bound coordinates.
    n=len(g)
    A=s.zeros(2*n)
    X=s.zeros(n)
    U=s.zeros(n)
    for i in range(n):
        A[i,i]=g.degree[i]+loads[i]/beta
        for j in g[i]: A[i,j]=-1
        A[i,n+i]=-loads[i]/beta
        A[n+i,i]=-1/beta
        A[n+i,n+i]=1/beta
    for j in range(n):
        B=A.copy()
        B[j,:]=s.zeros(1,2*n)
        B[j,j]=1
        rhs=s.ones(2*n,1)
        rhs[j]=0
        H=B.inv(method='DM')
        m=H*rhs
        u=H*(2*m)
        assert B*m==rhs and B*u==2*m
        X[:,j]=m[:n,:]
        U[:,j]=u[:n,:]
    return X,sum(U)/n**2-(sum(X)/n**2)**2

def direct(g,a,t,beta,tree):
    n=len(g)
    i=next(i for i in range(n) if g.degree[i]==1)
    j=next(iter(g[i]))
    T,_=generator(g,[Q(0)]*n,beta)
    R=[sum(T[:,j])/n for j in range(n)]
    C=sum(R)
    S=[sum(T[k,j]*(T[k,j]+R[j]) for j in range(n)) for k in range(n)]
    assert S[i]-S[j]==3*C-n*R[i]-n*(n-1)
    if tree:
        H=dict(nx.all_pairs_shortest_path_length(g))
        assert 2*C==sum(sum(q.values()) for q in H.values())
        for k in range(n):
            assert n*R[k]==n*sum(H[k].values())-C
            assert all(T[k,l]+T[l,k]==n*H[k][l] for l in range(n))
    x=[a]*n
    _,v=generator(g,x,beta)
    x[i]-=t
    x[j]+=t
    _,w=generator(g,x,beta)
    assert n**2*(w-v)==2*((C+n-1)*t**2-(1+a)*(S[i]-S[j])*t)

def full_checks():
    rng=Random(62149)
    count=0
    for n in range(3,10):
        for it in range(7):
            g=nx.Graph((i,rng.randrange(i)) for i in range(1,n))
            if it%2:
                for i,j in combinations(range(n-1),2):
                    if rng.randrange(3)==0:g.add_edge(i,j)
            a=Q(rng.randint(1,7),rng.randint(1,6))
            t=Q(it,6)*a
            beta=Q(rng.randint(1,7),rng.randint(1,6))
            direct(g,a,t,beta,nx.is_tree(g))
            count+=1
    print('Exact full-state transfer checks',count)

if __name__=='__main__':
    census()
    full_checks()
