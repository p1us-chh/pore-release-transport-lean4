"""Exact face enumeration in a grounded path model."""
import sympy as s
from itertools import combinations
Q=s.Rational
def model(n,twice=False):
 m=n-(2 if twice else 1)
 G=s.Matrix(m,m,lambda i,j:min(i+1,j+1)-(Q((i+1)*(j+1),m+1) if twice else 0))
 T=G*s.ones(m,1)
 D=s.diag(*T)
 H=D*G+G*D
 return G,T,H
def setup(n,twice=False,out=True):
 G,T,H=model(n,twice)
 p=H*s.ones(H.rows,1)
 if out:
  T=s.Matrix([0,*T]);p=s.Matrix([0,*p]);H=s.zeros(1,H.rows).col_join(H);H=s.zeros(H.rows,1).row_join(H)
 return T,H,p
def faces(n,twice=False,out=True):
 T,H,p=setup(n,twice,out)
 m=len(T)
 if twice:
  u=int(out)
  i=(m+u+1)//2
  P=s.zeros(m,i)
  for a in range(m):
   j=a if not a and out else min(a,m-1+u-a)
   P[a,j]=1 if (j==0 and out) or 2*j==m-1+u else Q(1,2)
  H=P.T*H*P;p=P.T*p;T=P.T*T;m=len(T)
 B=s.ones(m,1).row_join(T)
 for k in range(2,m+1):
  for a in combinations(range(m),k):
   if T[a[0]]==T[a[-1]]:continue
   C=B[a,:]
   D=H[a,a].row_join(-C).col_join(C.T.row_join(s.zeros(2)))
   Y=D.inv(method="DM")*((-p[a,:]).row_join(s.zeros(k,2)).col_join(s.zeros(2,1).row_join(s.eye(2))))
   R=p.row_join(s.zeros(m,2))+H[:,a]*Y[:k,:]-B*Y[k:,:]
   assert R[a,:].is_zero_matrix
   yield a,Y,R,Y[:k,:].col_join(R[[j for j in range(m) if j not in a],:])
def regions(n,K,twice=False,out=True):
 T,H,p=setup(n,twice,out)
 ans=[]
 for a,Y,R,M in faces(n,twice,out):
  l,r=min(T)*K,max(T)*K
  for u,v,w in M.tolist():
   if w>0:l=max(l,-(u+v*K)/w)
   if w<0:r=min(r,-(u+v*K)/w)
   if not w and u+v*K<0:r=l-1
   if l>=r:break
  if l<r:ans.append((l/K,r/K,tuple(i+1-int(out) for i in a)))
 ans.sort()
 assert ans[0][0]==min(T) and ans[-1][1]==max(T) and all(b[0]==a[1] for a,b in zip(ans,ans[1:]))
 return ans

"""Finite comparison between a triangular law, direct active-set systems, and
the full one- or two-surface absorbing generator. All computations are exact."""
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

def extreme_no_better(g,x):
 # Exact first-order inequality for ALL feasible allocations at each tested pair.
 R=lambda q:z3.RealVal(str(q))
 y=z3.Reals(' '.join('y'+str(i) for i in range(g.m+1)))
 S=z3.SolverFor('QF_LRA')
 S.add(*[v>=0 for v in y],*[v==0 for v in y[:g.f]])
 S.add(sum(y)==R(sum(x)),sum(R(t)*(v-R(w)) for t,v,w in zip(g.T,y,x))==0)
 S.add(sum(R(p)*(v-R(w)) for p,v,w in zip(g.check(x),y,x))<0)
 assert S.check()==z3.unsat

def check_order(x,y):
 for i in range(len(x)):
  if x[i]<y[i]:assert all(a<=b for a,b in zip(x[i:],y[i:]))
 assert all(sum(x[i:])<=sum(y[i:]) for i in range(len(x)))
def band_tests():
 counts=[0]*5
 for two in [False,True]:
  for n in range(3 if not two else 5,14 if not two else 21):
   for out in [True,False]:
    g=Fold(n,two,out);h=g.crit()
    if h is None:continue
    for K in [h/3,h,h+F(1,100),F(n),F(99*n)]:
     L=K/g.u;r=g.cells(L);counts[0]+=1;counts[1]+=len(r)
     if g.m<=6 and K in [h,F(n),F(99*n)]:
      ans=regions(n,sp.Rational(K),two,out)
      assert [(l/L,u/L,tuple(range(a,b+1))) for l,u,a,b in r]==ans,(n,K,two,out,r,ans)
      counts[2]+=1
     prev=None
     for l,u,a,b in r:
      x=g.solve(L,(l+u)/2,a,b)
      if g.m<=6 and K==n:extreme_no_better(g,x);counts[3]+=1
      if prev:
       check_order(prev,x);counts[4]+=1
      prev=x
 print('Curves, segments, alternative active-set sweeps, Z3 certificates, order checks',counts)
if __name__=='__main__':band_tests()


def certified_order():
 count=0
 for n in range(3,11):
  h=Fold(n,False)
  X=z3.Reals(" ".join("x"+str(i) for i in range(n)))
  Y=z3.Reals(" ".join("y"+str(i) for i in range(n)))
  R=lambda v:z3.RealVal(str(v))
  S=z3.SolverFor("QF_LRA")
  for x in [X,Y]:
   S.add(*[v>=0 for v in x])
   for i in range(1,n-1):
    d=R(h.bias[i])-R(h.al[i])*x[i]+sum(R(c)*v for c,v in zip(h.c[i],x))
    S.add(d>=0,z3.Implies(z3.And(sum(x[:i])>0,sum(x[i+1:])>0),d==0))
  S.add(sum(X)==sum(Y),sum(X)>0)
  gap=sum(R(t)*(y-x) for t,y,x in zip(h.T,Y,X))
  S.push()
  S.add(gap==0,z3.Or([x!=y for x,y in zip(X,Y)]))
  assert S.check()==z3.unsat
  S.pop()
  S.add(gap>0,z3.Or([z3.And(X[i]<Y[i],Y[j]<X[j]) for i in range(n) for j in range(i+1,n)]))
  assert S.check()==z3.unsat
  count+=2
 print("Z3 uniqueness and single-crossing tests, continuous budgets and moments:",count)
if __name__=='__main__':certified_order()
