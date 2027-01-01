import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import networkx as nx
from fractions import Fraction
import json,sys
from collections import Counter

def read(path):
 f=iter(open(path)); E=[]; G=nx.DiGraph()
 for line in f:
  j,u,v,a,b=map(int,line.split()); A=[list(map(int,next(f).split())) for _ in range(a)]; B=[list(map(int,next(f).split())) for _ in range(b)]; E.append((j,u,v,A,B)); G.add_edge(u,v)
 return E,G

def model(E):
 V={}; row={}; data={}; rhs=[]
 def var(k):return V.setdefault(k,len(V))
 def eq(k,r=0):
  if k not in row:row[k]=len(row);rhs.append(r)
  else:assert rhs[row[k]]==r
  return row[k]
 def add(r,c,x):data[r,c]=data.get((r,c),0)+x
 norm=eq(('norm',),1)
 for j,u,v,A,B in E:
  c=var(('edge',j));add(norm,c,1);add(eq(('visit',u)),c,-1);add(eq(('visit',v)),c,1)
  for i,(p,x,t,w,floor) in enumerate(A):
   rr=eq(('stock',u,i));add(rr,c,-p*floor)
   if t>=0:
    assert p==B[t][0]*w
    z=var(('inv',j,i));add(rr,z,-1)
    add(eq(('target',j,t)),z,1)
    add(eq(('target',j,t)),c,p*(floor-x))
   else:assert floor==x
  for k,(p,y) in enumerate(B):
   dest=var(('dest',j,k));rr=eq(('target',j,k));add(rr,c,p*y);add(rr,dest,-1);add(eq(('stock',v,k)),dest,1)
 for k,r in list(row.items()):
  if k[0]=='stock':add(r,var(('surplus',*k[1:])),-1)
 ij=list(data); M=coo_matrix(([data[k] for k in ij],([k[0] for k in ij],[k[1] for k in ij])),shape=(len(row),len(V))).tocsc();M.eliminate_zeros()
 return M,np.array(rhs),V,row

def solve(E):
 M,b,V,R=model(E);n=M.shape[1];r=linprog(np.zeros(n),A_eq=M,b_eq=b,bounds=(0,None),method='highs');print('model',M.shape,M.nnz,'status',r.status,flush=True)
 if r.status==2:
  cert=linprog(np.zeros(len(b)),A_ub=-M.T,b_ub=np.zeros(n),A_eq=b.reshape(1,-1),b_eq=[-1],bounds=(None,None),method='highs')
  print('dual status',cert.status,flush=True)
  if cert.success:
   for limit in (1,10,100,1000,1000000):
    y=[Fraction(float(v)).limit_denominator(limit) for v in cert.x]
    assert sum(v*int(w) for v,w in zip(y,b))==-1
    sums=[sum(y[i]*int(a) for i,a in zip(M.indices[M.indptr[j]:M.indptr[j+1]],M.data[M.indptr[j]:M.indptr[j+1]])) for j in range(n)]
    if min(sums)>=0:
     print('EXACT FARKAS',limit,'nonzero',sum(bool(v) for v in y),flush=True);return {'status':'exact_infeasible','dual':[str(v) for v in y]}
 if r.success:
  return {'status':'feasible_relaxation','support':[(k[1],r.x[i]) for k,i in V.items() if k[0]=='edge' and r.x[i]>1e-8]}
 return {'status':r.status}

def rank_check(E,G,results,output):
 out=[];total=0
 for C in results:
  e=[a for a in E if a[0] in C['edges']];M,b,V,R=model(e);y=list(map(Fraction,C['dual']))
  ranks={u:([(-y[i],k[2]) for k,i in R.items() if k[0]=='stock' and k[1]==u and y[i]],-y[R['visit',u]]) for u in C['vertices']}
  assert all(len(w)==1 and w[0][0]>0 for w,o in ranks.values())
  counts=Counter()
  for j,u,v,A,B in e:
   ((wu,iu),),ou=ranks[u];((wv,iv),),ov=ranks[v]
   x=[a[4] for a in A];dest=B[iv][1]
   for i,(p,a,t,w,f) in enumerate(A):
    if t==iv:dest+=w*(x[i]-a)
    if t>=0:assert (wu*p if i==iu else 0)>=(wv*p if t==iv else 0)
    else:assert f==a
   drop=wu*A[iu][0]*x[iu]+ou-wv*B[iv][0]*dest-ov
   assert drop>=1;counts[drop]+=1;total+=1
  print('component',len(ranks),'edges',len(e),'min drop histogram',sorted((str(k),v) for k,v in counts.items()))
  for u,(w,o) in ranks.items():out.append((u,w[0][1],w[0][0],o))
 print('verified',total,'edges')
 with open(output,'w') as f:
  for row in sorted(out):print(*row,file=f)

if __name__=='__main__':
 name=sys.argv[1] if len(sys.argv)>1 else 'core.txt'
 E,G=read(name);results=[]
 for s in nx.strongly_connected_components(G):
  e=[a for a in E if a[1] in s and a[2] in s]
  if not e:continue
  print('SCC',len(s),len(e),flush=True);results.append({'vertices':sorted(s),'edges':[a[0] for a in e],**solve(e)})
 json.dump(results,open(name+'.json','w'))
 if all(r['status']=='exact_infeasible' for r in results):rank_check(E,G,results,'rank_'+name)
