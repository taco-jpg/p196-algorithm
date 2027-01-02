import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
import sys
A=[list(map(int,l.split())) for l in open(sys.argv[1])]; G=np.array([a[5:7] for a in A],dtype=np.int32); ports=np.array([a[1] for a in A],dtype=np.int32)
# head code units first in base 19. q0 nonzero. Start all 18 for K=1.
cent=np.repeat(np.arange(len(A),dtype=np.int64),18); head=np.tile(np.arange(1,19,dtype=np.int64),len(A))
def scc(n,s,t):
 M=csr_matrix((np.ones(len(s),dtype=np.int8),(s,t)),shape=(n,n));c,lab=connected_components(M,directed=True,connection='strong');sizes=np.bincount(lab);live=(sizes[lab]>1)|(M.diagonal()!=0);return live,len(set(lab[live])),int(sizes.max(initial=0)),M.nnz
for k in range(1,int(sys.argv[2])+1):
 P=19**k
 if len(A)*P>=2**64:print("key range limit");break
 if k>1:
  cent=np.repeat(cent,19);head=np.repeat(head,19)+np.tile(np.arange(19,dtype=np.int64),len(head))* (P//19)
 key=lambda c,h:c.astype(np.uint64)*np.uint64(P)+h.astype(np.uint64)
 order=np.argsort(key(cent,head));cent=cent[order];head=head[order];keys=key(cent,head);n=len(keys)
 Q=np.array([(head//19**i)%19 for i in range(k)],dtype=np.int8);L=np.zeros(n,dtype=np.int8);D=[]
 for x in Q:
  v=x+L;D.append(v%10);L=v//10
 src=[];dst=[];ss=[];tt=[]
 for g in (0,1):
  gc=G[cent,g]
  for bit in (0,1):
   h=np.full(n,bit,dtype=np.int8);B=[]
   for q in Q[::-1]:
    x=q+h;B.append(x%10);h=x//10
   B=B[::-1];y=np.zeros(n,dtype=np.int64)
   for i in range(k): y+=(D[i]+(B[i] if not g else (B[i-1] if i else 1))).astype(np.int64)*19**i
   a=np.flatnonzero((h==g)&(gc>=0));v=key(gc[a],y[a]);j=np.searchsorted(keys,v);safe=j<n; a=a[safe];v=v[safe];j=j[safe];match=keys[j]==v;a=a[match];j=j[match];src.append(a);dst.append(j)
   exact=(L[a]==ports[cent[a]]) & (bit==1-ports[cent[a]])
   if g: exact &= (B[-1][a]==9*ports[cent[a]])
   ss.append(a[exact]);tt.append(j[exact])
 s=np.concatenate(src);t=np.concatenate(dst); live,c,m,e=scc(n,s,t);es=np.concatenate(ss);et=np.concatenate(tt);full,fc,fm,fe=scc(n,es,et)
 print('K',k,'states',n,'edges',e,'cyclic',int(live.sum()),'SCC',c,'largest',m,'exact edges',fe,'exact cyclic',int(full.sum()),'exact SCC',fc,flush=True)
 if full.any():
  ix=np.flatnonzero(full);print('WITNESS candidates',[(int(cent[i]),int(head[i])) for i in ix[:20]],flush=True);break
 cent=cent[live];head=head[live]
 if not len(cent):break
 if len(cent)*19>15000000:print('limit next layer');break
