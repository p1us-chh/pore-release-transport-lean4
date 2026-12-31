"""Folded models and direct tests of the unreduced absorbing generator."""
from fractions import Fraction as F
import sympy as sp
import z3

class Fold:
 def __init__(self,n,two,out=True):
  self.n=n; self.u=1+int(two)
  self.N=N=F(n,self.u); self.m=m=(n-1)//self.u
  self.f=int(not out)
  self.d=d=[N-i for i in range(m+1)]
  self.w=w=[F(1)]*m+[d[m]]
  self.T=T=[i*(2*N-1-i)/2 for i in range(m+1)]
  self.al=al=[(2*T[i]-d[i])/d[i] for i in range(m+1)]
  self.bias=q=[7*(2*r-1)/6 for r in d]
  self.c=c=[[2+(T[i]+T[j])/(d[i]*(d[i]-1)) if i<j else F(0) for j in range(m+1)] for i in range(m+1)]
  self.caps=[q[i]/al[i] if self.f<i<m else None for i in range(m+1)]
  assert all(q[i]>0 and al[i]>0 for i in range(1,m))
  assert all(q[i-1]>q[i] and al[i-1]<al[i] for i in range(2,m))
  for i in range(m+1):
   assert T[i]==sum(min(i,j)*v for j,v in enumerate(w))
   assert sum(t*v for t,v in zip(T[i:],w[i:]))==d[i]*T[i]+(d[i]-1)*d[i]*(2*d[i]-1)/6
 def crit(self):
  m,f=self.m,self.f
  if m<=f+1:return None
  z=self.u*self.caps[m-1];n=self.n
  if self.u==1:assert z==F(7,n*(n-1)-4)
  elif n%2:assert z==F(28,n*(n-2)-9)
  else:assert z==F(56,n*(n-2)-16)
  return z
 def D(self,i,x):
  return self.bias[i]-self.al[i]*x[i]+sum(c*v for c,v in zip(self.c[i],x))
 def solve(self,L,B,a,b):
  f,m,T=self.f,self.m,self.T
  assert f<=a<=b<=m
  x=[F(0)]*(m+1)
  if a==b:
   x[a]=L
   return x
  y=x[:];z=x[:];z[b]=F(1)
  for i in range(b-1,a,-1):
   y[i]=self.D(i,y)/self.al[i]
   z[i]=(self.D(i,z)-self.bias[i])/self.al[i]
   assert y[i]>0 and z[i]>0
  def cost(p):return sum((T[i]-T[a])*v for i,v in enumerate(p))
  assert cost(z)>0
  t=(B-L*T[a]-cost(y))/cost(z)
  x=[u+t*v for u,v in zip(y,z)]
  x[a]=L-sum(x)
  assert all(self.D(i,x)==0 for i in range(a+1,b))
  assert sum(x)==L and sum(s*v for s,v in zip(T,x))==B
  return x
 def check(self,x):
  m,T,w,d=self.m,self.T,self.w,self.d
  y=[u+v for u,v in zip(x,w)]
  u=[sum(min(i,j)*v for j,v in enumerate(y)) for i in range(m+1)]
  p=[t*u[i]+sum(min(i,j)*r*v for j,(r,v) in enumerate(zip(T,y))) for i,t in enumerate(T)]
  r=[(p[i]-p[i-1])/d[i] if i>0 else None for i in range(m+1)]
  assert all(r[i+1]-r[i]==self.D(i,x) for i in range(1,m))
  return p
 def cells(self,L):
  T,f,m=self.T,self.f,self.m
  rows=[]
  for a in range(f,m):
   for b in range(a+1,m+1):
    x=self.solve(L,0,a,b);y=self.solve(L,1,a,b)
    def constraints(z):
     return [z[a],z[b]]+[self.D(i,z) for i in [a,b] if f<i<m]
    lo,hi=T[a]*L,T[b]*L
    for v,t in zip(constraints(x),constraints(y)):
     if v<t:lo=max(lo,-v/(t-v))
     if v>t:hi=min(hi,-v/(t-v))
     if t==v and v<0:hi=lo-1;break
    if lo<hi:rows.append((lo,hi,a,b))
  rows.sort()
  assert rows[0][0]==T[f]*L and rows[-1][1]==T[m]*L
  for p,q in zip(rows,rows[1:]):
   assert p[1]==q[0] and p[2]<=q[2] and p[3]<=q[3]
   assert self.solve(L,p[1],p[2],p[3])==self.solve(L,q[0],q[2],q[3])
  assert len(rows)<=2*(m-f)-1
  assert all(any(a<i<b for l,r,a,b in rows)==(L>self.caps[i]) for i in range(f+1,m))
  for l,r,a,b in rows:
   x=self.solve(L,(l+r)/2,a,b)
   assert all((a<=i<=b)==(v>0) and v>=0 for i,v in enumerate(x))
   p=self.check(x);s=(p[b]-p[a])/(T[b]-T[a])
   assert all(p[i]>=p[a]+s*(T[i]-T[a]) for i in range(f,m+1))
  return rows


"""Physical moment tests using the unreduced mobile/bound generator."""
import sympy as sp
import z3
from random import Random
Q=sp.Rational
def physical(n,edges,E,x,beta):
 L=sp.zeros(n)
 for i,j,c in edges:
  L[i,i]+=c;L[j,j]+=c;L[i,j]-=c;L[j,i]-=c
 A=L.row_join(sp.zeros(n)).col_join(sp.zeros(n,2*n))
 for i in range(n):
  A[i,i]+=x[i]/beta;A[i,n+i]-=x[i]/beta;A[n+i,n+i]=1/beta;A[n+i,i]=-1/beta
  if i in E:A[i,:]=sp.zeros(1,2*n);A[i,i]=1
 b=sp.ones(2*n,1)
 for i in E:b[i]=0
 ZZ=A.inv(method="DM");Xfull=ZZ*b;Ufull=2*ZZ*Xfull
 assert A*Xfull==b and A*Ufull==2*Xfull
 X=Xfull[:n,:];U=Ufull[:n,:]
 B=L.copy();f=sp.ones(n,1)
 for i in E:B[i,:]=sp.zeros(1,n);B[i,i]=1;f[i]=0
 T=B.inv(method="DM")*f
 for i in range(n):
  if i in E:assert X[i]==U[i]==T[i]==0
  else:
   assert (L*X)[i]==1+x[i]
   assert (L*U)[i]==2*((1+x[i])*X[i]+beta*x[i])
 m=sum(X)/n
 assert m==(sum(T)+T.dot(x))/n
 return T,X,m,sum(U)/n-m*m
def difference(n,edges,E,x,y,beta):
 T,X,m,V=physical(n,edges,E,x,beta)
 _,Y,l,W=physical(n,edges,E,y,beta)
 z=X-Y;t=Q(2,7)
 C=(sum((e-(m-l))**2 for e in z)+sum((T[i]+T[j])*w*(z[i]-z[j])**2 for i,j,w in edges))/n
 vv=physical(n,edges,E,t*x+(1-t)*y,beta)[-1]
 assert vv==t*V+(1-t)*W-t*(1-t)*C
 assert C>=0 and (C==0)==all(x[i]==y[i] for i in range(n) if i not in E)

def compare(g,x,beta):
 n,E=g.n,({0} if g.u==1 else {0,g.n-1})
 d=[i if g.u==1 else min(i,n-1-i) for i in range(n)]
 edges=[(i,i+1,1) for i in range(n-1)]
 T,X,m,V=physical(n,edges,E,x,beta)
 z=[F(sum(x[i] for i in range(n) if d[i]==j))/g.u for j in range(g.m+1)]
 y=[q+w for q,w in zip(z,g.w)]
 Z=[sum(min(i,j)*q for j,q in enumerate(y)) for i in range(g.m+1)]
 atom=sum(t*q for t,q in zip(g.T,z))
 F0=sum(t*q*v for t,q,v in zip(g.T,y,Z))
 assert list(T)==[g.T[i] for i in d]
 assert m==sum(t*q for t,q in zip(g.T,y))/g.N
 zeta=[X[i]-Z[d[i]] for i in range(n)]
 C=(sum(q*q for q in zeta)+sum((T[i]+T[i+1])*(zeta[i]-zeta[i+1])**2 for i in range(n-1)))/n
 assert V==2*(F0+beta*atom)/g.N-m*m+C
 assert (C==0)==all(x[i]==z[d[i]]/g.w[d[i]] for i in range(n) if i not in E)
 return m,V
def z3fold():
 # Detect a nonzero antisymmetric fluctuation with zero penalty.
 for n in range(3,14):
  g=Fold(n,True);z=z3.Reals(' '.join('z'+str(i) for i in range(n)))
  weights=[g.T[min(i,n-1-i)] for i in range(n)]
  S=z3.SolverFor("QF_NRA")
  S.add(z[0]==0,z[n-1]==0,*[z[i]==-z[n-1-i] for i in range(n)])
  S.add(sum(q*q for q in z)+sum(z3.RealVal(str(weights[i]+weights[i+1]))*(z[i]-z[i+1])**2 for i in range(n-1))<=0)
  S.add(z3.Or([q!=0 for q in z]))
  assert S.check()==z3.unsat
def surface():
 rng=Random(729)
 a=b=c=0
 for n in range(2,11):
  for d in range(6):
   E=set(rng.sample(range(n),rng.randrange(1,n+1)))
   edges=[(i,rng.randrange(i),Q(rng.randint(1,5),rng.randint(1,5))) for i in range(1,n)]
   edges.extend((i,j,Q(rng.randint(1,5),rng.randint(1,5))) for i in range(n) for j in range(i) if rng.random()<.16)
   x=sp.Matrix([Q(rng.randint(0,7),rng.randint(1,5)) for _ in range(n)])
   y=sp.Matrix([Q(rng.randint(0,6),rng.randint(1,6)) if i in E or d%2 else x[i] for i in range(n)])
   difference(n,edges,E,x,y,Q(7,4));a+=1
 for two in [False,True]:
  for n in range(3,15):
   g=Fold(n,two)
   for k in range(4):
    x=sp.Matrix([Q(rng.randint(0,7),rng.randint(1,5)) for _ in range(n)])
    compare(g,x,Q(2,3));b+=1
   for out in [False,True]:
    g=Fold(n,two,out)
    if g.m==g.f:continue
    L=F(n,g.u);S=g.cells(L)
    for l,r,i,j in S[::max(1,len(S)//3)]:
     z=g.solve(L,(l+r)/2,i,j)
     d=[k if not two else min(k,n-1-k) for k in range(n)]
     x=sp.Matrix([Q(z[k]/g.w[k]) for k in d])
     B=sum(t*q for t,q in zip(g.T,z))
     assert sum(x)==n
     m,V=compare(g,x,Q(4,3));c+=1
     if two and n>=4:
      y=x.copy();y[0]+=y[n-1];y[n-1]=0
      assert compare(g,y,Q(4,3))==(m,V)
      for k in range(1,n//2):
       if x[k]>0:
        y[k]+=y[n-1-k];y[n-1-k]=0
        mt,W=compare(g,y,Q(4,3));assert mt==m and W>V
        break
 z3fold()
 print("Grounded graph curvature tests:",a,"asymmetric path tests:",b,"optimal layer lifts:",c,"Z3:",11)
if __name__=='__main__':surface()
