from body import rows,body,head,good
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
import sys
from functools import lru_cache
body=lru_cache(maxsize=500000)(body)
head=lru_cache(None)(head)

def components(n,src,dst,grow):
    mat=coo_matrix((np.ones(len(src),dtype=np.int8),(src,dst)),shape=(n,n)).tocsr()
    nc,labels=connected_components(mat,directed=True,connection='strong')
    ok=(labels[src]==labels[dst])&grow
    live=np.zeros(nc,dtype=bool);live[labels[src[ok]]]=True
    return live[labels],np.bincount(labels)[live]

def main(p):
    bnodes=[(m,w) for m in range(2*p) for w in rows(p,m)]
    idx={x:i for i,x in enumerate(bnodes)}
    src=[];dst=[];gg=[]
    for i,(m,w) in enumerate(bnodes):
        for g in (0,1):
            for nw,*_ in body(w,g):
                y=((m+g)%(2*p),nw)
                j=idx.get(y)
                if j is not None:src.append(i);dst.append(j);gg.append(g)
    live,sizes=components(len(bnodes),np.array(src),np.array(dst),np.array(gg,dtype=bool))
    bs=[x for i,x in enumerate(bnodes) if live[i]];idx={x:i for i,x in enumerate(bs)}
    print('p',p,'body',len(bnodes),'live',len(bs),'SCCs',len(sizes),file=sys.stderr,flush=True)
    del bnodes,src,dst,gg
    src=[];dst=[];gg=[]
    for i,(m,w) in enumerate(bs):
        for g in (0,1):
            for nw,*_ in body(w,g):
                j=idx.get(((m+g)%(2*p),nw))
                if j is not None:
                    for q in range(1,19):
                        for h,nq in head(q):
                            if g==h:src.append(i*18+q-1);dst.append(j*18+nq-1);gg.append(g)
    live,sizes=components(len(bs)*18,np.array(src),np.array(dst),np.array(gg,dtype=bool))
    print('p',p,'headbody live',sum(live),'SCCs',len(sizes),'largest',sorted(sizes)[-15:],file=sys.stderr,flush=True)
    del src,dst,gg
    li=np.flatnonzero(live);remap=np.full(len(live),-1,dtype=np.int32);remap[li]=np.arange(len(li))
    print(p,len(li))
    for k in li:
        i,q=divmod(int(k),18);q+=1;m,w=bs[i];es=[]
        for g,nq in head(q):
            for nw,l,h,z in body(w,g):
                j=idx.get(((m+g)%(2*p),nw))
                if j is not None and live[j*18+nq-1]:es.append((g,nq,l,h,z,int(remap[j*18+nq-1])))
        print(m,*w,q,len(es),*(v for e in es for v in e))
if __name__=='__main__':main(int(sys.argv[1]))
