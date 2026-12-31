"""Perfect outlets on weighted graphs. Exact first and second moments.
The full two-layer generator supplies an independent comparison.
beta denotes the mean lifetime of a bound episode. Capacities absorb kappa.
"""
from random import Random
from sympy import Matrix, zeros, ones, Rational as Q

def lap(n,E):
    L=zeros(n)
    for i,j,k in E:
        L[i,i]+=k;L[j,j]+=k;L[i,j]-=k;L[j,i]-=k
    return L

def solve(L,c,beta):
    n=L.rows
    M,S=zeros(n),zeros(n)
    for j in range(n):
        A=zeros(2*n)
        for i in range(n):
            for k in range(n):A[i,k]=L[i,k]
            A[i,i]+=c[i]/beta
            A[i,n+i]=-c[i]/beta
            A[n+i,i]=-1/beta
            A[n+i,n+i]=1/beta
        A[j,:]=zeros(1,2*n);A[j,j]=1
        z=ones(2*n,1);z[j]=0
        G=A.inv()
        m=G*z
        s=2*G*m
        assert A*m==z and A*s==2*m
        M[:,j]=m[:n,0];S[:,j]=s[:n,0]
    return M,S

def test(L,c,f,beta,t):
    n=L.rows;u=ones(n,1);B=ones(n)
    K=sum(c);assert K==sum(f) and K>0
    T=solve(L,zeros(n,1),beta)[0]
    C=sum(T)/n;assert T*u==C*u
    h=K/n
    def values(c):
        M,S=solve(L,c,beta)
        mu=sum(M)/(n*n)
        curve=M.T*u/n
        variance=sum(S)/(n*n)-mu**2
        delay=(c.T*M*u)[0]/(n*K)+beta
        assert mu==(1+h)*C/n
        b=(1+h)*T.T*u/n-curve
        assert sum(b)==0 and L*b==c-h*u
        assert M==(1+h)*T+b*u.T-u*b.T
        assert delay==mu+beta+(b.T*L*b)[0]/K
        assert (c==h*u)==(delay==mu+beta)
        return variance,curve
    v0,r0=values(c)
    v1,r1=values(f)
    vt,rt=values((1-t)*c+t*f)
    d=r0-r1
    assert L*d==f-c
    A=C*(d.T*L*d)[0]+n*(d.T*d)[0]
    assert vt==(1-t)*v0+t*v1-2*t*(1-t)*A/n**2
    assert (A==0)==(c==f) and A>=0
    return v0,v1,vt,C

def path(n):
    return lap(n,[(i,i+1,1) for i in range(n-1)])
if __name__=='__main__':
    beta=Q(1);t=Q(1,2)
    for k in [0,Q(1,4),Q(1,2),Q(3,4),1]:
        print("path",k,test(path(3),ones(3,1),Matrix([1-k,1+2*k,1-k]),beta,t))
    rng=Random(9831)
    count=0
    for n in range(1,11):
        for _ in range(16):
            E=[(i,rng.randrange(i),Q(rng.randrange(1,7),rng.randrange(1,5))) for i in range(1,n)]
            E.extend((i,j,Q(rng.randrange(1,4),rng.randrange(1,7))) for i in range(n) for j in range(i) if rng.random()<.2)
            L=lap(n,E)
            c=Matrix([Q(rng.randrange(1,6),rng.randrange(1,4)) for i in range(n)])
            f=Matrix([Q(rng.randrange(1,7),rng.randrange(1,3)) for i in range(n)])
            f=f*sum(c)/sum(f)
            test(L,c,f,Q(rng.randrange(1,6),rng.randrange(1,5)),Q(rng.randrange(1,12),12))
            count+=1
    print("Full generator, energy and strict curvature checks",count)
