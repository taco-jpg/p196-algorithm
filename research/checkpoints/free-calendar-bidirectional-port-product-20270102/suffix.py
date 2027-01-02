import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
import sys
A=np.loadtxt('/tmp/core4.txt',dtype=np.int64,usecols=(0,1,5,6));P=A[:,1];G=A[:,2:4];nC=len(A)
def scc(n,s,t):
 M=csr_matrix((np.ones(len(s),dtype=np.int8),(s,t)),shape=(n,n));M.data[:]=1;c,lab=connected_components(M,directed=True,connection='strong');size=np.bincount(lab);live=(size[lab]>1)|(M.diagonal()!=0);return live,len(set(lab[live])),M.nnz
cent=np.unique(np.load("/tmp/prefix11.npz")["cent"]);head=np.zeros(len(cent),dtype=np.int64)
for j in range(1,int(sys.argv[1])+1):
 base=19**j
 cent=np.repeat(cent,19);head=np.repeat(head,19)+np.tile(np.arange(19,dtype=np.int64),len(head))*(base//19)
 key=lambda c,h:c*base+h
 order=np.argsort(key(cent,head));cent=cent[order];head=head[order];keys=key(cent,head);n=len(keys)
 Q=np.array([(head//19**i)%19 for i in range(j)],dtype=np.int8);b=P[cent].astype(np.int8);h=1-b;B=[]
 for q in Q:
  x=q+h;B.append(x%10);h=x//10
 src=[];dst=[]
 for l in (0,1):
  c=np.full(n,l,dtype=np.int8);D=[]
  for q in Q[::-1]:
   x=q+c;D.append(x%10);c=x//10
  D=D[::-1]
  for g in (0,1):
   gc=G[cent,g];a=np.flatnonzero((c==b)&(gc>=0)&((B[0]==9*b) if g else True))
   y=np.zeros(len(a),dtype=np.int64)
   for i in range(j):
    if not g or i<j-1:y+=(D[i][a]+(B[i+1][a] if g else B[i][a])).astype(np.int64)*19**i
    else:y+=D[i][a].astype(np.int64)*19**i
   for extra in (range(10) if g else (0,)):
    v=key(gc[a],y+extra*19**(j-1));k=np.searchsorted(keys,v);ok=k<n;aa=a[ok];kk=k[ok];match=keys[kk]==v[ok];src.append(aa[match].astype(np.int32));dst.append(kk[match].astype(np.int32))
 s=np.concatenate(src);t=np.concatenate(dst);live,c,e=scc(n,s,t)
 print('suffix',j,'nodes',n,'edges',e,'cyclic',int(live.sum()),'scc',c,flush=True)
 cent=cent[live];head=head[live];np.savez('/tmp/restricted%d.npz'%j,cent=cent,head=head)
 if not len(cent) or len(cent)*19>12000000:break
