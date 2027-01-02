import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
import sys
A=np.loadtxt('/tmp/core4.txt',dtype=np.int64,usecols=(0,1,5,6));G=A[:,2:4];ports=A[:,1]
cent=np.repeat(np.arange(len(A),dtype=np.int64),18);head=np.tile(np.arange(1,19,dtype=np.int64),len(A))
def scc(n,s,t):
 M=csr_matrix((np.ones(len(s),dtype=np.int8),(s,t)),shape=(n,n));c,lab=connected_components(M,directed=True,connection='strong');sizes=np.bincount(lab);live=(sizes[lab]>1)|(M.diagonal()!=0);return live,len(set(lab[live])),M.nnz
for k in range(1,int(sys.argv[1])+1):
 P=19**k
 if len(A)*P>=2**64:break
 if k>1:
  cent=np.repeat(cent,19);head=np.repeat(head,19)+np.tile(np.arange(19,dtype=np.int64),len(head))*(P//19)
 key=lambda c,h:c.astype(np.uint64)*np.uint64(P)+h.astype(np.uint64)
 order=np.argsort(key(cent,head));cent=cent[order];head=head[order];keys=key(cent,head);n=len(keys)
 Q=np.array([(head//19**i)%19 for i in range(k)],dtype=np.int8);L=np.zeros(n,dtype=np.int8);D=[]
 for x in Q:
  v=x+L;D.append(v%10);L=v//10
 src=[];dst=[]
 for g in (0,1):
  gc=G[cent,g]
  for bit in (0,1):
   h=np.full(n,bit,dtype=np.int8);B=[]
   for q in Q[::-1]:
    x=q+h;B.append(x%10);h=x//10
   B=B[::-1];y=np.zeros(n,dtype=np.int64)
   for i in range(k):y+=(D[i]+(B[i] if not g else (B[i-1] if i else 1))).astype(np.int64)*19**i
   a=np.flatnonzero((h==g)&(gc>=0));v=key(gc[a],y[a]);j=np.searchsorted(keys,v);safe=j<n;a=a[safe];v=v[safe];j=j[safe];match=keys[j]==v;a=a[match];j=j[match];src.append(a.astype(np.int32));dst.append(j.astype(np.int32))
 s=np.concatenate(src);t=np.concatenate(dst);live,c,e=scc(n,s,t)
 print('prefix',k,n,e,int(live.sum()),c,flush=True)
 cent=cent[live];head=head[live];np.savez('/tmp/prefix%d.npz'%k,cent=cent,head=head)
 if not len(cent) or len(cent)*19>15000000:break
