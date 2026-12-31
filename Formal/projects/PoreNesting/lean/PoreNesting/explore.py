"""Exact parametric KKT exploration. No inverse uses floating point."""
from fractions import Fraction as F
import networkx as nx, math, random
from collections import Counter


def solve(A,Y):
    n=len(A)
    if n==0: return [],1
    a=[row+b for row,b in zip(A,Y)]
    w=len(a[0])
    old=1
    for k in range(n):
        p=a[k][k]
        assert p>0
        for i in range(k+1,n):
            v=a[i][k]
            a[i][k]=0
            for j in range(k+1,w):
                a[i][j]=(p*a[i][j]-v*a[k][j])//old
        old=p
    z=[[0]*(w-n) for _ in a]
    for i in range(n-1,-1,-1):
        for j in range(w-n):
            z[i][j]=(old*a[i][n+j]-sum(a[i][k]*z[k][j] for k in range(i+1,n)))//a[i][i]
    return z,old


def green(g,unit_tree=False):
    n=len(g)
    if unit_tree:
        d=dict(nx.all_pairs_shortest_path_length(g))
        s=[sum(d[i].values()) for i in range(n)]
        w=sum(s)
        return [[n*(s[i]+s[j])-w-n*n*d[i][j] for j in range(n)] for i in range(n)]
    q=[[1]*n for i in range(n)]
    for i,j,w in g.edges(data='weight',default=1):
        q[i][j]-=n*w
        q[j][i]-=n*w
        q[i][i]+=n*w
        q[j][j]+=n*w
    a,d=solve(q,[[int(i==j) for j in range(n)] for i in range(n)])
    y=[[n*n*x-d for x in row] for row in a]
    w=math.gcd(*(u for row in y for u in row))
    return [[u//w for u in row] for row in y]


def prices(h):
    n=len(h)
    d=[h[i][i] for i in range(n)]
    tr=sum(d)
    e=[[sum(x*y for x,y in zip(i,j)) for j in h] for i in h]
    s=[e[i][i]-3*sum(x*y for x,y in zip(h[i],d)) for i in range(n)]
    m=[[2*(tr*h[i][j]+e[i][j]) for j in range(n)] for i in range(n)]
    return s,m


def affine(s,m,a):
    n=len(s)
    a=sorted(a)
    u=a[0]
    B=a[1:]
    A=[[m[i][j]-m[u][j]-m[i][u]+m[u][u] for j in B] for i in B]
    Y=[[s[u]-s[i],m[u][u]-m[i][u]] for i in B]
    zz,D=solve(A,Y)
    p=[0]*n
    q=[0]*n
    for i,(x,y) in zip(B,zz):p[i]=x;q[i]=y
    p[u]=-sum(p)
    q[u]=D-sum(q)
    b=[]
    for i in range(n):
        if i in a: b.append((p[i],q[i]))
        else:b.append((D*(s[i]-s[u])+sum((m[i][j]-m[u][j])*p[j] for j in a),sum((m[i][j]-m[u][j])*q[j] for j in a)))
    return p,q,D,b



def face_signs(g,h):
    # Every nonempty face of the mass simplex. Compare the stationary
    # derivative on the face with the Green-entry condition.
    n=len(g)
    _,m=prices(h)
    pos=True
    for mask in range(1,1<<n):
        a={i for i in range(n) if mask & (1<<i)}
        _,q,d,_=affine([0]*n,m,a)
        assert sum(q)==d
        value={sum(m[i][j]*q[j] for j in a) for i in a}
        assert len(value)==1
        if min(q)<0:pos=False
    return pos

def check_small_networks():
    rng=random.Random(72140)
    seen=0
    for g in nx.graph_atlas_g():
        n=len(g)
        if not (2 <= n <= 4 and nx.is_connected(g)):continue
        for _ in range(12):
            for i,j in g.edges:g[i][j]['weight']=rng.randint(1,19)
            h=green(g)
            tr=sum(h[i][i] for i in g)
            assert all(n*h[i][j]<tr for i in g for j in g if i!=j)
            assert face_signs(g,h)
            seen+=1
    print('Small connected weighted networks',seen)

def slopes(G):
    n=len(G)
    d=dict(nx.all_pairs_shortest_path_length(G))
    h=[sum(d[i].values()) for i in range(n)]
    W=sum(h)//2
    criterion=2*W+n*(n-1)-n*max(h)
    leaf=max((i for i in G if G.degree[i]==1),key=lambda i:h[i])
    b=next(iter(G[leaf]))
    g=green(G,True)
    tr=sum(g[i][i] for i in G)
    assert max(n*g[i][j] for i in G for j in G if i!=j)==n*g[leaf][b]==tr-2*n*criterion
    return criterion,leaf,b,g

def sample(m):
    arr=[[],[],[]]
    for n in range(1,m+1):
        bad=boundary=0
        best=None
        if n==1:
            for a in arr:a.append(0)
            continue
        for g in nx.nonisomorphic_trees(n):
            gap,u,v,h=slopes(g)
            bad+=gap<0
            boundary+=gap==0
            best=min(best,gap) if best is not None else gap
            if n<=9:assert face_signs(g,h)==(gap>=0)
            if gap<0:
                _,M=prices(h)
                assert M[u][v]>M[v][v]
                # Fixed extra price. The mark wins at small mass, then the neighbor alone wins.
                cost=[max(abs(x) for row in M for x in row)*8]*n
                cost[u]=0
                cost[v]=F(M[u][v]-M[v][v],2)
                eps=cost[v]/(2*(M[u][u]-M[v][u]))
                assert 0<eps<1
                for j in range(n):
                    if j!=u:assert cost[u]+eps*M[u][u]<cost[j]+eps*M[j][u]
                    if j!=v:assert cost[v]+M[v][v]<cost[j]+M[j][v]
        print(n,best,bad,boundary,flush=True)
        arr[0].append(best);arr[1].append(bad);arr[2].append(boundary)
    print(arr)

    assert arr[0]==[0,2,5,8,10,10,6,-2,-17,-38,-69,-108,-160,-222,-300]
    assert arr[1]==[0,0,0,0,0,0,0,2,13,43,119,332,900,2394,6270]
    assert arr[2]==[0,0,0,0,0,0,0,2,1,0,2,2,8,0,27]

if __name__=='__main__':
    check_small_networks()
    sample(15)
