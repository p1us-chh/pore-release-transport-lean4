"""Exact parametric KKT exploration. No inverse uses floating point."""
from fractions import Fraction as F
import networkx as nx, itertools, math, random, sys
from collections import Counter
from functools import reduce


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


def path(g,tree=False):
    h=green(g,tree)
    n=len(g)
    s,m=prices(h)
    t=F(0)
    a={i for i in range(n) if s[i]==min(s)}
    seen=set()
    while t<1:
        key=(t,tuple(sorted(a)))
        if key in seen:raise ArithmeticError(('degenerate',key,list(g.edges(data=True))))
        seen.add(key)
        p,q,d,b=affine(s,m,a)
        fix=[i for i,(x,y) in enumerate(b) if x*t.denominator+y*t.numerator<0 or (x*t.denominator+y*t.numerator==0 and y<0)]
        if fix:
            a.symmetric_difference_update(fix)
            continue
        a0={i for i in a if p[i] or q[i]}
        end=min([F(1)]+[F(x,-y) for x,y in b if y<0])
        assert t<end
        yield t,end,a0,p,q,d,b
        if end==1:return
        t=end
        a.symmetric_difference_update(i for i,(x,y) in enumerate(b) if y<0 and x*t.denominator+y*t.numerator==0)


def events(seq):
    ev=[]
    seen=set()
    prev=set()
    for t,end,a,p,q,d,b in seq:
        if prev-a: ev.append(('exit',tuple(sorted(prev-a))))
        if (a-prev)&seen: ev.append(('return',tuple(sorted((a-prev)&seen))))
        if any(q[i]<0 for i in a):ev.append(('decrease',tuple(i for i in a if q[i]<0)))
        if any(p[i]+q[i]<0 for i in a):ev.append(('shrink',tuple(i for i in a if p[i]+q[i]<0)))
        seen.update(a)
        prev=a
    return ev




def broom(n,t):
    g=nx.path_graph(t+1)
    for i in range(t+1,n):g.add_edge(t,i)
    return g



def weighted():
    g=nx.path_graph(6)
    for i,w in enumerate([2,1,8,3,5]):g[i][i+1]['weight']=w
    return g

def data(g):
    n=len(g)
    h=green(g)
    # h = Q G
    Q=sum(g[0][j].get('weight',1)*(h[0][0]-h[j][0]) for j in g[0])*n//(n-1)
    assert all(sum(g[i][j].get('weight',1)*(h[i][k]-h[j][k]) for j in g[i])*n == Q*(n*(i==k)-1) for i in range(n) for k in range(n))
    s,m=prices(h)
    return n,h,Q,s,m

def witness(g,extra=0):
    n,h,Q,s,m=data(g)
    fac=F(extra)*Q/n
    m=[[int((m[i][j]+2*fac*h[i][j])*fac.denominator) for j in range(n)] for i in range(n)]
    s=[u*fac.denominator for u in s]
    t=F(0);a={i for i in range(n) if s[i]==min(s)}
    seq=[]
    while t < 1:
        p,q,d,b=affine(s,m,a)
        assert all(x+y*t>=0 for x,y in b)
        end=min([F(1)]+[F(x,-y) for x,y in b if y<0])
        assert t<end
        seq.append((t,end,a.copy(),p,q,d,b))
        t=end
        a.symmetric_difference_update(i for i,(x,y) in enumerate(b) if y<0 and x+y*t==0)
    return seq

def kstage(t,n):
    return n*t/(1-t) if t<1 else '∞'



import sympy as sp
from pathlib import Path
import json


def make(g,boost=0):
    n=len(g); seq=witness(g,boost)
    assert len(seq)==8
    ks=[]
    for k,(t,u,a,p,q,d,b) in enumerate(seq):
        K=kstage(t,n)
        x=[(K+n)*F(xx+t*yy,d) for xx,yy in zip(p,q)]
        den=math.lcm(*(x0.denominator for x0 in x))
        v=[int(xx*den) for xx in x]
        assert sum(v)==K*den
        ks.append(dict(a=den,b=sum(v),v=v))
    r=[F(p[i]+q[i],d) for i in range(n)]
    den=math.lcm(*(f.denominator for f in r))
    ks.append(dict(a=0,b=den,v=[int(xx*den) for xx in r]))
    A=[[g[i][j].get('weight',1) if g.has_edge(i,j) else 0 for j in range(n)] for i in range(n)]
    L=sp.diag(*[sum(row) for row in A])-sp.Matrix(A)
    G=(L+sp.ones(n)/n).inv()-sp.ones(n)/n
    T=sp.Matrix(n,n,lambda i,j:n*(G[i,i]-G[i,j]))
    D=math.lcm(*(int(xx.q) for xx in T))
    t=[[int(xx*D) for xx in row] for row in T.tolist()]
    R=list(map(sum,t));M=[[R[i]-n*z for z in row] for i,row in enumerate(t)]
    y=[n*sum(t[j][i]*(n*t[j][i]+R[j]) for j in range(n)) for i in range(n)]
    H=[[2*((sum(R)+n*D*boost)*M[i][j]+sum(M[i][k]*M[k][j] for k in range(n))) for j in range(n)] for i in range(n)]
    for row in ks:
        a,b,v=row['a'],row['b'],row['v']
        P=[(n*a+b)*y[i]+sum(H[i][j]*v[j] for j in range(n)) for i in range(n)]
        row['pk']=min(P)
        row['elig']=[i for i,w in enumerate(P) if w==min(P)]
    for u,v in zip(ks,ks[1:]):
        active={i for i in range(n) if u['v'][i]+v['v'][i]>0}
        assert active<=set(u['elig']) and active<=set(v['elig'])
    return dict(n=n,Z=boost,A=A,D=D,t=t,R=R,M=M,y=y,H=H,K=ks)



def validate(g,e,cuts,active,peak,stop):
    c=make(g,e)
    rows=c['K']
    n=len(g)
    assert cuts == [F(r['b'],r['a']) for r in rows[1:-1]]
    assert rows[0]['a']==1 and rows[0]['b']==0 and rows[-1]['a']==0
    Y=sp.Matrix(c['t'])/c['D']
    R=Y*sp.ones(n,1)/n
    C=sum(R)
    G=(R*sp.ones(1,n)-Y)/n
    H=2*((C+e)*G+n*G*G)
    S=sp.Matrix([sum(Y[j,i]*(Y[j,i]+R[j]) for j in range(n)) for i in range(n)])
    intervals=[]
    for L,U in zip(rows,rows[1:]):
        det=L['a']*U['b']-U['a']*L['b']
        assert det>0
        a0=F(L['b'],L['a'])
        a1=F(U['b'],U['a']) if U['a'] else None
        supp={i for i in range(n) if L['v'][i]+U['v'][i]>0}
        intervals.append(supp)
        for P in (L,U):
            assert min(P['v'])>=0 and sum(P['v'])==P['b']
            price=(P['a']+sp.Rational(P['b'],n))*S+H*sp.Matrix(P['v'])
            assert all(price[i]==min(price) for i in supp)
        for K in [a0,(a0+a1)/2 if a1 is not None else a0+101]:
            x=[F((U['b']-K*U['a'])*u+(K*L['a']-L['b'])*v,det) for u,v in zip(L['v'],U['v'])]
            assert sum(x)==K and min(x)>=0
            if K==0:continue
            if K<=peak:assert x[0]==K
            if peak<K<=stop:assert x[0]==(stop-K)*peak/(stop-peak)
            assert (x[0]>0)==(K<stop or K>cuts[3])
    assert intervals==active
    print('order',n,'shift',e,'knots',','.join(map(str,cuts)))
    print('interior supports',intervals)

def run():
    common=[{0},{0,1},{1},{1,2},{0,1,2}]
    tail=[set(range(4)),set(range(5)),set(range(12))]
    for g,e,vals,supp in [
        (weighted(),0,[(34,4299),(34,29),(1097,782),(402242,284077),(1053915464,256046249),
         (84910495828,17548732193),(567228477611,74354781186)],common+[{0,1,2,4},set(range(5)),set(range(6))]),
        (broom(12,4),0,[(1,92),(1,3),(64,175),(133,314),(928677,809225),
         (1880067808,683246315),(121120782946,7594967961)],common+tail),
        (broom(12,4),3,[(8,747),(8,23),(128,355),(8,21),(640072,566145),
         (61738796,22831059),(32316614056,2104189489)],common+tail)]:
        cuts=[F(p,q) for p,q in vals]
        validate(g,e,cuts,supp,cuts[0],cuts[1])
    counts=[0]
    for n in range(2,13):
        count=0
        for g in nx.nonisomorphic_trees(n):
            seq=list(path(g,True))
            count += int(any(k=='return' for k,w in events(seq)))
        counts.append(count)
    assert counts==[0]*11+[1]
    print('Unlabelled trees with a return, orders 1 through 12',counts)

if __name__=='__main__':run()
