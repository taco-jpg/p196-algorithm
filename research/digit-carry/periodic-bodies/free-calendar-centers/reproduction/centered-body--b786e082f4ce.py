"""Exact periodic true-center profile and head graph.
Python 3 with networkx. No Lean proof claim.
"""
from itertools import product
from functools import lru_cache
import networkx as nx
import argparse
@lru_cache(None)
def body_edges(w,g):
    p=len(w)
    if all(x==9 for x in w):
        return [(tuple([18 if e==0 else 0]*p),(e,e,9*(1-e) if g else -1)) for e in (0,1)]
    l=next(int(w[-j]>9) for j in range(1,p+1) if w[-j]!=9)
    h=next(int(w[j]>9) for j in range(p) if w[j]!=9)
    a=[];b=[];u=l;v=h
    for x in w:
        u,d=divmod(x+u,10);a.append(d)
    for x in reversed(w):
        v,d=divmod(x+v,10);b.append(d)
    b.reverse();assert u==l and v==h
    return [(tuple(a[i]+b[(i-g)%p] for i in range(p)),(l,h,b[-1] if g else -1))]
def body_states(p,m):
    groups=[];seen=set()
    for j in range(p):
        if j in seen:continue
        group={j,(m-1-j)%p};seen|=group;groups.append(group)
    options=[range(0,19,2) if m%2 and (m//2)%p in group else range(19) for group in groups]
    for vals in product(*options):
        w=[0]*p
        for group,v in zip(groups,vals):
            for j in group:w[j]=v
        w=tuple(w)
        if any(p%d==0 and all(w[i]==w[i%d] for i in range(p)) for d in range(1,p)):continue
        yield w
@lru_cache(None)
def head_edges(q):
    out=[]
    for v in (0,1):
        g,b=divmod(q+v,10);u,a=divmod(q,10)
        nxt=a+(1 if g else b)
        if nxt>0:out.append((g,nxt))
    return tuple(set(out))
def robust(w):
    return any(q>=10 for q in w) and any(q not in (0,11) for q in w)
def graph(p):
    d=nx.MultiDiGraph()
    for m in range(2*p):
        for w in body_states(p,m):
            if robust(w):
                for q in range(1,19):d.add_node((m,w,q))
    for m,w,q in list(d.nodes):
        for g,nq in head_edges(q):
            for nw,port in body_edges(w,g):
                y=((m+g)%(2*p),nw,nq)
                if y in d:d.add_edge((m,w,q),y,g=g,port=port)
    return d
def live_components(d):
    return [C for C in nx.strongly_connected_components(d) if any(v['g'] for _,_,v in d.subgraph(C).edges(data=True))]
def profiles(G,p):
    if sum(G)%(2*p):return {}
    out={}
    for m in range(2*p):
        for w in body_states(p,m):
            stack=[(w,(),())]
            for g in G:
                stack=[(v,ports+(x,),rows+(row,)) for row,ports,rows in stack if robust(row) for v,x in body_edges(row,g)]
            for row,ports,rows in stack:
                if row==w:out.setdefault(ports,[]).append((m,rows))
    return out
def write_targets(G,p):
    print(''.join(map(str,G)))
    for k in profiles(G,p):
        print(''.join(chr(65+(l*20+h*10+z if g else l*2+h)) for (l,h,z),g in zip(k,G)))
def write_live(p):
    d=graph(p);C=live_components(d);nodes=sorted(set().union(*C));idx={v:i for i,v in enumerate(nodes)}
    print(len(nodes))
    for m,w,q in nodes:
        dest=[-1]*38
        for _,y,v in d.out_edges((m,w,q),data=True):
            if y in idx:dest[v['g']*19+y[2]]=idx[y]
        print(m,*w,q,*dest)
def classify():
    for p in range(1,5):
        d=graph(p);C=live_components(d)
        print('p',p,'nodes',len(d),'edges',d.number_of_edges(),'growth SCCs',sorted((len(c),d.subgraph(c).number_of_edges(),sum(v['g'] for _,_,v in d.subgraph(c).edges(data=True))) for c in C))
        calendars=set()
        for c in C:
            h=d.subgraph(c)
            for x,y,k,v in h.edges(keys=True,data=True):
                if not v['g']:continue
                path=[x]+nx.shortest_path(h,y,x);G=[v['g']]
                for u,z in zip(path[1:],path[2:]):G.append(next(iter(h[u][z].values()))['g'])
                calendars.add(min(tuple(G[i:]+G[:i]) for i in range(len(G)) if G[i]))
        print('shortest calendars', [''.join(map(str,g)) for g in sorted(calendars,key=lambda z:(len(z),z))])
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--live',type=int);a.add_argument('--targets');a.add_argument('--p',type=int,default=4);z=a.parse_args()
    if z.live:write_live(z.live)
    elif z.targets:write_targets(tuple(map(int,z.targets)),z.p)
    else:classify()
