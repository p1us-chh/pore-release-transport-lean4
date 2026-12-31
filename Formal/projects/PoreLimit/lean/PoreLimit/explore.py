"""Self-contained cross-check of the activation and localization laws."""

"""Check the directional derivatives without numerical differentiation."""
import networkx as nx
import sympy as s
from itertools import combinations
from random import Random
from z3 import Reals,And,Or,unsat,SolverFor
Q=s.Rational
def lap(n,edges):
 L=s.zeros(n)
 for i,j,c in edges:
  L[i,i]+=c;L[j,j]+=c;L[i,j]-=c;L[j,i]-=c
 return L
def two(a,b,u,v,c):
 return lap(a+b,[(i,j,u if j<a else v if i>=a else c) for i,j in combinations(range(a+b),2)])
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
def test(L,rng):
 n=L.rows;uu=s.ones(n,1);G,R,T,F=data(L)
 beta=Q(rng.randint(1,6),rng.randint(1,6))
 x=s.Matrix([Q(rng.randint(0,8),rng.randint(1,4)) for i in range(n)])
 if sum(x)==0:x[0]=1
 K=sum(x);scale=sum(R)
 w=1+K/n
 z=s.Matrix([Q(rng.randint(1,7),rng.randint(1,6)) for i in range(n)])
 z*=K/sum(z)
 u=G*x;v=G*(z-x)
 X,U,V=full(L,x,beta)
 Y,A,W=full(L,z,beta)
 H=w*F+2*scale*u+2*n*G*u
 assert X==w*T+u*uu.T-uu*u.T
 assert H==w*F+2*scale*u-2*T*u+2*R.dot(u)*uu
 assert W-V==Q(2,n*n)*(H.dot(z-x)+scale*(z-x).dot(v)+n*v.dot(v))
 t=Q(1,5)
 assert full(L,x+t*(z-x),beta)[2]-V==Q(2,n*n)*(t*H.dot(z-x)+t*t*(scale*(z-x).dot(v)+n*v.dot(v)))
 return len(set(R))==1,len(set(F))==1
def nxL(gr):
 g=nx.convert_node_labels_to_integers(gr)
 return lap(len(g),[(i,j,1) for i,j in g.edges()])
def counts():
 sizes=[]
 for n in range(2,11):
  count=0
  for g in nx.nonisomorphic_trees(n):
   G,R,T,F=data(nxL(g))
   count+=int(len(set(F))==1)
  sizes.append(count)
 return sizes
def fingerprints():
 ar=[];at=[]
 for n in range(3,14):
  for graph,out in [(nx.path_graph(n),ar),(nx.star_graph(n-1),at)]:
   F=data(nxL(graph))[-1];q=n*(max(F)-min(F));assert q.is_integer
   out.append(int(q))
 return ar,at
def families():
 for a,b,u,v,c in [(2,2,5,2,10),(2,3,9,16,24)]:
  L=two(a,b,u,v,c)
  G,R,T,F=data(L)
  print('blocks',a,b,u,v,c,'R',list(R),'F',list(F),'T',T)
  assert (len(set(R))==1)==(a!=b) and (len(set(F))==1)==(a==b)
  den=s.ilcm(*[t.q for t in T])
  print('Scale conductance by 1/',den,' T = ',den*T,'R',den*R,'F',den**2*F,flush=True)
 print('constant-score tree counts from order 2:',counts(),flush=True)
 print('score ranges, multiplied by order',fingerprints(),flush=True)
 x,y,z,A,B=Reals("x y z A B")
 p= A*(x*x-3*z*x+2*z*z)-B*(y*y-3*z*y+2*z*z)
 q=SolverFor("QF_NRA")
 q.add(And(A==B,A>0,p==0,x!=y,x+y!=3*z))
 assert q.check()==unsat
 print("Z3 two equal blocks: only x=y or x+y=3z.")
def run():
 families()
 rng=Random(2233);tot=0
 for name,g in [('Frucht',nx.frucht_graph()),('Petersen',nx.petersen_graph()),('dodecahedron',nx.dodecahedral_graph()),('K3,3',nx.complete_bipartite_graph(3,3)),('a',None),('b',None)]:
  L=nxL(g) if g else (two(2,2,5,2,10) if name=='a' else two(2,3,9,16,24))
  print(name,test(L,rng),flush=True);tot+=1
 for n in range(1,11):
  for g in [nx.path_graph(n),nx.star_graph(n-1),nx.cycle_graph(n),nx.complete_graph(n)]:
   test(nxL(g),rng);tot+=1
  for k in range(7):
   E=[(i,rng.randrange(i),Q(rng.randrange(1,11),rng.randrange(1,7))) for i in range(1,n)]
   E.extend((i,j,Q(rng.randrange(1,9),rng.randrange(1,7))) for i in range(n) for j in range(i) if rng.random()<.28)
   test(lap(n,E),rng);tot+=1
 print('full two-state system gradient checks:',tot,flush=True)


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


"""Exact checks for support thresholds and the long-channel limit."""


def one_block(n,w):
 a=(n-w)//2
 k=cutoff(n,a)
 assert k>F(w-2,4)
 # The outer threshold is found from an independent Lagrange system for the price.
 if n<=16:
  G,R,T,W=data(nxL(nx.path_graph(n)))
  H=2*(sum(R)*G+n*G**2)
  I=list(range(a,n-a)); m=len(I)
  f=W[I,:]
  mat=H.extract(I,I).row_join(s.ones(m,1)).row_join(f/n)
  B=mat.col_join(s.Matrix([[1]*m+[0,-1],[1]+[0]*(m+1)]))
  sol=B.inv(method='DM')*(-f.col_join(s.zeros(2,1)))
  assert sol[-1]==k
  assert list(sol[:m,0])==construct(n,k)[1][a:n-a]
 if n<=35:
  r=z3.Real("K")
  U=z3.SolverFor("QF_LRA")
  x,y=par(n,0,a)[-2],par(n,1,a)[-2]
  v=z3.RealVal(str(x))+r*z3.RealVal(str(y-x))
  U.add(z3.Or(z3.Xor(r>z3.RealVal(str(k)),v>0),z3.And(r<=z3.RealVal(str(F(w-2,4))),v>=0)))
  assert U.check()==z3.unsat
 return k

def power_limit(w,n,k):
 a=(n-w)//2
 u,A,q,b,H,S,Q0,c,X,l=par(n,k,a)
 x=[b-(Q0-l)*h-l*((i==0)+(i==w-1)) for i,h in enumerate(H)]
 assert sum(x)==k and min(x)>0 and par(n,k,a-1)[-2]<0
 if w==1:return abs(x[0]-k)
 return max([abs(n*(X-(4*k-w+2)/8)+3*k*(w-2)/8)]+[abs(n*(t-F(1,4))-3*k/4) for t in x[1:-1]])

def series_limit():
 # Formal rational-function coefficients at u=1/n=0, tested with SymPy.
 u,k=s.symbols("u k")
 A=(u**(-2)-1)/6
 S={1:s.Integer(2),2:s.Integer(1)}
 for w in range(3,17):
  S[w]=s.cancel(1-1/(1+S[w-2]+1/A))
  a=(1/u-w)/2; b=1+2*k*u; q=(w*b-k)/2
  c=(a*q/2+a*(a-1)*b/6)/A
  X=s.cancel((b-q*S[w]-(1-S[w])*c)/(1-a/(a+1)*(1-S[w])))
  k0=s.cancel(-X.subs(k,0)/(X.subs(k,1)-X.subs(k,0)))
  assert k0.subs(u,0)==Q(w-2,4)
  assert k0.diff(u).subs(u,0)==3*Q(w-2,4)**2
  assert s.cancel(X.subs(u,0)-(4*k-w+2)/8)==0
  assert s.cancel(X.diff(u).subs(u,0)+3*k*(w-2)/8)==0
 print("SymPy expansions at inverse length zero: widths 3 through 16")

def support_test():
 series_limit()
 ctr=mat=z=0
 for n in range(3,107):
  h=0
  for w in range(3+(n%2==0),n+1,2):
   k=one_block(n,w)
   assert k>h
   h=k
   S=profile(n,w)[0];A=F(n*n-1,6)
   assert w-2/S>=F(w*(w-1)*(w-2),12*A+2*w*(w-2))
   ctr+=1;mat+=n<=16;z+=n<=35
 print('Interior cutoffs strictly ordered and bounded:',ctr,'direct symmetric matrix checks:',mat,'Z3 all-budget signs:',z)
 lim=0
 for w in range(1,32):
  for f in (F(1,12),F(1,2),F(1)):
   k=(max(0,w-2)+min(2,w)*f)/4
   n=1000000+w
   e=power_limit(w,n,k);ee=power_limit(w,n+1000000,k)
   assert (e==0==ee) or ee*19<e*10
   if w>2:
    k0=F(w-2,4)
    ds=[abs((N+w)*(cutoff(N+w,N//2)-k0)-3*k0**2) for N in (10**6,2*10**6)]
    assert ds[1]*19<ds[0]*10
   lim+=1
 print('Exact long-channel tests (two lengths per case, through width 31):',lim)
 for n in (6,7,20,21,100,101,1000,1001):
  a=next(t for t in range((n+1)//2) if par(n,1,t)[-2]>0);w=n-2*a
  h=par(n,1,a)
  print('K=1',n,'support',w,'left value',h[-2],'next cutoff',cutoff(n,a-1))
if __name__=='__main__':support_test()
