"""Verify the path design by exact matrix solves, full generators and linear arithmetic."""
import networkx as nx
import sympy as s
Q=s.Rational
def lap(n,edges):
 L=s.zeros(n)
 for i,j,c in edges:
  L[i,i]+=c;L[j,j]+=c;L[i,j]-=c;L[j,i]-=c
 return L
def full(L,x,beta):
 n=L.rows;T=s.zeros(n);U=s.zeros(n)
 A=L.row_join(s.zeros(n)).col_join(s.zeros(n,2*n))
 for i in range(n):
  A[i,i]+=x[i]/beta;A[i,n+i]-=x[i]/beta
  A[n+i,n+i]=1/beta;A[n+i,i]=-1/beta
 for j in range(n):
  B=A.copy()
  B[j,:]=s.zeros(1,2*n);B[j,j]=1
  z=s.ones(2*n,1);z[j]=0
  M=B.inv(method="DM")
  t=M*z;u=M*(2*t)
  assert B*t==z and B*u==2*t
  T[:,j]=t[:n,:];U[:,j]=u[:n,:]
 return T,U,sum(U)/n**2-(sum(T)/n**2)**2
def data(L):
 n=L.rows;I=s.eye(n);J=s.ones(n)/n
 G=(L+J).inv(method="DM")-J
 assert G.T==G and L*G==I-J
 R=(n*G.diagonal()).T
 T=s.ones(n,1)*R.T-n*G
 F=(T.multiply_elementwise(T+s.ones(n,1)*R.T))*s.ones(n,1)
 B=n**2*(G**2).diagonal().T-3*n*G*R
 assert F-B==2*R.dot(R)*s.ones(n,1)
 return G,R,T,F
def nxL(gr):
 g=nx.convert_node_labels_to_integers(gr)
 return lap(len(g),[(i,j,1) for i,j in g.edges()])

"""Exact active interval solution for the mobile-start design problem."""
from fractions import Fraction as F
from functools import lru_cache
import z3

@lru_cache(None)
def profile(n,s):
 A=F(n*n-1,6)
 if s==1:return (F(2),)
 if s==2:return (F(1),F(1))
 v=profile(n,s-2)
 r=1/(1+v[0]+1/A)
 return (1-r,)+tuple(r*x for x in v)+(1-r,)

def par(n,K,a):
 s=n-2*a
 A=F(n*n-1,6);K=F(K)
 q=(n+K)/2;b=1+2*K/n
 H=profile(n,s);S=H[0]
 Q=q-a*b;c=a*Q/2+a*(a-1)*b/6
 w=F(a,a+1);M=1-w*(1-S)
 X=(b-Q*S-(1-S)*c/A)/M
 u=c/A-w*X
 return s,A,q,b,H,S,Q,c,X,u

def cutoff(n,a):
 x=par(n,0,a)[-2]
 d=par(n,1,a)[-2]-x
 assert d>0,(n,a,x,d)
 if n-2*a==1:return F(0)
 return -x/d

def L(f):
 return [2*y-f[max(i-1,0)]-f[min(i+1,len(f)-1)] for i,y in enumerate(f)]

def construct(n,K):
 K=F(K);assert K>0
 for a in range((n-1)//2+1):
  s,A,q,b,H,S,D,c,X,u=par(n,K,a)
  if X>=0:break
 assert X>=0 and D>b/3 and 0<=u<D and (a==0 or u>0),(n,K,a,X,D,b,u)
 assert sum(H)==2 and H==H[::-1] and max(H)==S and min(H)>0
 x=[F(0)]*n
 for i,h in enumerate(H):
  x[a+i]=b-(D-u)*h-u*((i==0)+(i==s-1))
 assert sum(x)==K and min(x)>=0 and x[a]==(X if s>1 else K)
 p=[i*((a+1-i)*(3*q-b*(a+1+i))/6-A*X/(a+1)) for i in range(a+1)]
 assert p[a]==A*u and all(d>0 for d in p[1:])
 z=[sum(p[i+1:])+sum(p[n-i:]) for i in range(n)]
 y=L(L(z))
 assert all(y[i]==x[i]+A*ell-b+q*((i==0)+(i==n-1)) for i,ell in enumerate(L(x)))
 assert min(z)==0 and min(x)>=0 and sum(t*r for t,r in zip(x,z))==0
 assert (x[0]>0)==(K>cutoff(n,0))
 return a,x,z

def fingerprints():
 v=[cutoff(n,0) for n in range(3,12)]
 return [[t.numerator for t in v],[t.denominator for t in v],
         [sum(t>0 for t in construct(n,1)[1]) for n in range(3,19)]]

def direct(n,K):
 a,x,z=construct(n,K)
 L=nxL(nx.path_graph(n))
 G,R,T,W=data(L)
 K=Q(K);X=s.Matrix(x);I=s.ones(n,1);Z=s.Matrix(z)
 assert all(W[i-1]-W[i]==Q(n*i*(n-i)*(n-2*i),6) for i in range(1,n))
 assert sum(R)==n*Q(n*n-1,6)
 H=2*sum(R)*G+2*n*(G**2)
 Y=((1+K/n)*W+H*X)/(2*n)
 assert Y-Z==min(Y)*I
 B=list(range(a,n-a))
 r=len(B)
 M=H.extract(B,B).row_join(s.ones(r,1)).col_join(s.Matrix([[1]*r+[0]]))
 sol=M.inv(method='DM')*((-(1+K/n)*W[B,:]).col_join(s.Matrix([K])))
 assert X[B,:]==sol[:-1,:]
 return X

def eval_a(n,a,k):
 s,A,q,b,H,S,D,c,X,u=par(n,k,a)
 x=[F(0)]*n
 for i,h in enumerate(H):
  x[a+i]=b-(D-u)*h-u*((i==0)+(i==s-1))
 p=[i*((a+1-i)*(3*q-b*(a+1+i))/6-A*X/(a+1)) for i in range(a+1)]
 return x,[sum(p[i+1:])+sum(p[n-i:]) for i in range(n)]

def interval(n,a):
 # A solver checks all real budgets in this interval at once.
 # The dual variable is pinned to the actual matrix price via its second Laplacian.
 k=z3.Real("k")
 def R(x):return z3.RealVal(str(x))
 y,Z=eval_a(n,a,0);t,W=eval_a(n,a,1)
 x=[R(u)+R(v-u)*k for u,v in zip(y,t)]
 z=[R(u)+R(v-u)*k for u,v in zip(Z,W)]
 A=R(F(n*n-1,6))
 rhs=[u+A*d-(1+2*k/n)+(n+k)/2*((i==0)+(i==n-1)) for i,(u,d) in enumerate(zip(x,L(x)))]
 S=z3.SolverFor('QF_LRA');S.add(k>0,k>=R(cutoff(n,a)))
 if a>0:S.add(k<=R(cutoff(n,a-1)))
 S.add(z3.Or([sum(x)!=k]+[u<0 for u in x+z]+[z[i]!=0 if a<=i<n-a else x[i]!=0 for i in range(n)]+[r!=v for r,v in zip(rhs,L(L(z)))]))
 assert S.check()==z3.unsat,(n,a,S)
 if a:
  b=cutoff(n,a-1)
  assert eval_a(n,a-1,b)==eval_a(n,a,b)
def paths():
 print("Threshold fingerprints",fingerprints())
 ni=nd=ng=nb=0
 for n in range(3,33):
  S=profile(n,n)[0]
  assert 2<n*S<4 and F(n*(n*S-2),4-n*S)==cutoff(n,0)
  c=[cutoff(n,a) for a in range((n+1)//2)]
  assert c[-1]==0 and all(x>y for x,y in zip(c,c[1:]))
  for a in range(len(c)):
   interval(n,a);ni+=1
  grid=c[:-1]+[(x+y)/2 for x,y in zip(c,c[1:])]+[F(1,10**3),F(n),F(3*n),F(10**4),F(1)]
  for k in sorted(set(grid)):
   a,x,z=construct(n,k);nb+=1
   if n<=13 or (n<=20 and k==n):
    assert list(direct(n,k))==x;nd+=1
  if n<=12:
   P=nxL(nx.path_graph(n))
   for k in [c[0]/2,F(n)]:
    x=s.Matrix(construct(n,k)[1]);u=s.ones(n,1)*Q(k)/n
    v=full(P,x,Q(5,3))[2];w=full(P,u,Q(5,3))[2]
    assert v<w;ng+=1
  if n<=10:print('order',n,'cutoffs',*[str(e) for e in c],'unit mean load',*[str(e) for e in construct(n,n)[1]])
 assert construct(3,3)[1]==[F(4,5),F(7,5),F(4,5)]
 assert construct(4,1)[1]==[F(1,24),F(11,24),F(11,24),F(1,24)]
 print('All real capacity intervals certified by Z3:',ni)
 print('Exact construction tests:',nb,'SymPy restricted solves:',nd,'full generator comparisons:',ng)
if __name__=='__main__':paths()
