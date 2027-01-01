from itertools import product
import networkx as nx
import sys

def rows(p,m):
    seen=set();groups=[]
    for j in range(p):
        if j not in seen:
            s={j,(m-1-j)%p};seen|=s;groups.append(s)
    for vals in product(*(range(0,19,2) if m%2 and (m//2)%p in s else range(19) for s in groups)):
        w=[0]*p
        for s,v in zip(groups,vals):
            for j in s:w[j]=v
        yield tuple(w)

def body(w,g):
    p=len(w)
    if all(x==9 for x in w):
        return [(tuple([18 if e==0 else 0]*p),e,e,9*(1-e)) for e in (0,1)]
    l=next(int(w[-j]>9) for j in range(1,p+1) if w[-j]!=9)
    h=next(int(w[j]>9) for j in range(p) if w[j]!=9)
    a=[];b=[];u=l;v=h
    for x in w:u,d=divmod(x+u,10);a.append(d)
    for x in reversed(w):v,d=divmod(x+v,10);b.append(d)
    b.reverse();assert u==l and v==h
    return [(tuple(a[i]+b[(i-g)%p] for i in range(p)),l,h,b[-1])]

def head(q):
    return {(g,q%10+(1 if g else b)) for v in (0,1) for g,b in [divmod(q+v,10)] if q%10+(1 if g else b)>0}

def good(w):return max(w)>=10 and any(q not in (0,11) for q in w)

def main(p):
    d=nx.DiGraph()
    for m in range(2*p):
        for w in rows(p,m):
            x=(m,w)
            for g in (0,1):
                for y,*_ in body(w,g):
                    n=(m+g)%(2*p)
                    if n%2 and y[(n//2)%p]%2:continue
                    assert all(y[j]==y[(n-1-j)%p] for j in range(p))
                    d.add_edge(x,(n,y))
    C=[s for s in nx.strongly_connected_components(d) if any(a[0]!=b[0] for a,b in d.subgraph(s).edges())]
    live=set().union(*C)
    print('p',p,'body vertices',len(d),'growth-live',len(live),'components',len(C),file=sys.stderr,flush=True)
    del d
    h=nx.DiGraph()
    for m,w in live:
        for q in range(1,19):
            x=(m,w,q)
            for g,nq in head(q):
                for nw,l,v,z in body(w,g):
                    y=((m+g)%(2*p),nw,nq)
                    if y[:2] in live:h.add_edge(x,y)
    C=[s for s in nx.strongly_connected_components(h) if any(a[0]!=b[0] for a,b in h.subgraph(s).edges())]
    live=set().union(*C);nodes=sorted(live);idx={x:i for i,x in enumerate(nodes)}
    print('p',p,'headbody growth-live',len(live),'components',len(C),'sizes',sorted(map(len,C))[-20:],'nonrobust',sum(not good(w) for m,w,q in live),file=sys.stderr,flush=True)
    print(p,len(nodes))
    for m,w,q in nodes:
        es=[]
        for g,nq in head(q):
            for nw,l,v,z in body(w,g):
                y=((m+g)%(2*p),nw,nq)
                if y in idx:es.append((g,nq,l,v,z,idx[y]))
        print(m,*w,q,len(es),*(v for e in es for v in e))
if __name__=='__main__':main(int(sys.argv[1]))
