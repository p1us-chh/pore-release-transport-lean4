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
if __name__=='__main__':run()
