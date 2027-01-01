import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np
from fractions import Fraction
from math import lcm
import json

def read(path):
 f=iter(open(path));E=[];G=nx.DiGraph()
 for line in f:
  j,u,v,a,b,t=map(int,line.split());A=[list(map(int,next(f).split())) for _ in range(a)];B=[list(map(int,next(f).split())) for _ in range(b)];E.append((j,u,v,A,B,t));G.add_edge(u,v)
 return E,G

def solve(E):
 V={};rr=[];cc=[];dd=[];rhs=[]
 def var(k):return V.setdefault(k,len(V))
 def add(coef,b):
  i=len(rhs);rhs.append(b)
  for k,w in coef.items():
   if w:rr.append(i);cc.append(var(k));dd.append(w)
 def sub(d,k,x):d[k]=d.get(k,0)-x
 for j,u,v,A,B,t in E:
  d={};sub(d,('o',u),1);sub(d,('o',v),-1)
  for i,(p,x,z,w,f) in enumerate(A):
   assert f==x
   sub(d,('w',u,i),p*f)
   if z>=0:
    assert p==B[z][0]*w
    a={};sub(a,('w',u,i),1);sub(a,('w',v,z),-1);add(a,0)
  for k,(p,y) in enumerate(B):sub(d,('w',v,k),-p*y)
  add(d,-t)
 M=coo_matrix((dd,(rr,cc)),shape=(len(rhs),len(V))).tocsr();M.sum_duplicates(); M.eliminate_zeros()
 b=np.array(rhs);bounds=[None]*len(V)
 for k,i in V.items():bounds[i]=(None,None) if k[0]=='o' else (0,None)
 print('LP',M.shape,M.nnz,flush=True)
 r=linprog(np.zeros(len(V)),A_ub=M,b_ub=b,bounds=bounds,method='highs',options={'time_limit':45})
 print('status',r.status,r.message,flush=True)
 if not r.success:return {'status':r.status}
 for n in (1,10,100,1000,1000000):
  y=[Fraction(float(x)).limit_denominator(n) for x in r.x]
  good=all(y[i]>=0 for k,i in V.items() if k[0]=='w') and all(sum(int(a)*y[j] for j,a in zip(M.indices[M.indptr[i]:M.indptr[i+1]],M.data[M.indptr[i]:M.indptr[i+1]]))<=z for i,z in enumerate(rhs))
  if good:
   scale=lcm(*(z.denominator for z in y));print('EXACT',n,'scale',scale,'weights',sum(bool(y[i]) for k,i in V.items() if k[0]=='w'),flush=True)
   return {'status':'exact_rank','rank':[[*k,int(y[i]*scale)] for k,i in V.items() if y[i]],'scale':scale}
 return {'status':'unverified_float_rank'}
if __name__=='__main__':
 E,G=read('alternate_graph.txt');result=[]
 for s in nx.strongly_connected_components(G):
  e=[a for a in E if a[1] in s and a[2] in s];n=sum(a[5] for a in e)
  if not n:continue
  print('SCC',len(s),len(e),n,flush=True);result.append({'vertices':sorted(s),'edges':[a[0] for a in e],**solve(e)})
  json.dump(result,open('alternate_rank.json','w'))
