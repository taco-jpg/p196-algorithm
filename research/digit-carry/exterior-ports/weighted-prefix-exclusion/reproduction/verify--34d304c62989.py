"""All-width opposite-port P53 exclusion. Python 3 + networkx; no Lean claim."""
from collections import deque
import networkx as nx

L = (1,0,0,1,0,1,0,1,1,0,1,0)
G = (1,0,0,0)*3
CENTERS = (-1,*range(0,19,2))

def trim(q):
    r=0
    while r<len(q) and q[r]==9: r+=1
    return q[r:],r

def shortstep(t,q,c):
    a=(9,)+q+(() if c<0 else (c,))+q[::-1]+(9,)
    z=[]; l=L[t]
    for x in a:
        l,d=divmod(x+l,10); z.append(d)
    if l!=1-L[t]: return None
    if G[t]: z.append(z[-1])
    m=len(z)//2
    v,r=trim(tuple(z[i]+z[-1-i] for i in range(m)))
    assert r>=1
    return v,2*z[m] if len(z)%2 else -1,G[t]+2-2*r

def longstep(t,q,b):
    h=[b]
    for x in reversed(q): h.append((x+h[-1])//10)
    h.reverse()
    if h[0]!=1-L[t]: return None
    l=L[t]; d=(9+h[0])%10; v=[]
    for i,x in enumerate(q):
        l,u=divmod(x+l,10); w=(x+h[i+1])%10
        v.append(u+(d if G[t] else w)); d=w
    v,r=trim(tuple(v))
    return v,G[t]-2*r

def edge(g,a,b,w):
    if not g.has_edge(a,b) or g[a][b]['w']<w: g.add_edge(a,b,w=w)

def graph(states,k):
    g=nx.DiGraph(); g.add_nodes_from(states)
    for t,q,c in states:
        at=(t,q); edge(g,at,(t,q,c),0)
        while q:
            q=q[:-1]; prev=(t,q); edge(g,prev,at,0); at=prev
    for t,q,c in states:
        a=(t,q,c); u=(t+1)%12
        if c is not None:
            r=shortstep(t,q,c)
            if r is None: continue
            v,cc,w=r
            dest=(u,v[:k],None) if len(v)>=k else (u,v,cc)
            if dest in states: edge(g,a,dest,w)
        else:
            for b in (0,1):
                r=longstep(t,q,b)
                if r is None: continue
                v,w=r; dest=(u,v)
                if dest in g: edge(g,a,dest,w)
    return g

def cyclic(g):
    return [c for c in nx.strongly_connected_components(g)
            if len(c)>1 or any(g.has_edge(a,a) for a in c)]

def potential(g,c):
    h={a:0 for a in c}; todo=deque(c); queued=set(c)
    while todo:
        a=todo.popleft(); queued.remove(a)
        for b,e in g[a].items():
            if b not in c: continue
            v=h[a]+e['w']
            if v<=h[b]: continue
            h[b]=v
            assert v<=len(c), 'Positive-cycle guard: no certificate'
            if b not in queued: todo.append(b); queued.add(b)
    assert all(h[b]>=h[a]+e['w'] for a in c for b,e in g[a].items() if b in c)
    return h

def run():
    states={(t,(),c) for t in range(12) for c in CENTERS}
    states.update((t,(a,),None) for t in range(12) for a in range(19) if a!=9)
    expected=[46,196,928,4364,272,0]
    for k in range(1,7):
        if k>1:
            new=set()
            for t,q,c in states:
                if c is not None: new.add((t,q,c)); continue
                assert len(q)==k-1
                new.update((t,q+(a,),None) for a in range(19))
                new.update((t,q,cc) for cc in CENTERS)
            states=new
        g=graph(states,k); cs=cyclic(g)
        print('K',k,'states',len(states),'vertices',len(g),'edges',g.number_of_edges(),
              'cyclic SCCs',len(cs),'cyclic vertices',sum(map(len,cs)))
        if k==5:
            tight=[]
            for c in cs:
                h=potential(g,c)
                z=nx.DiGraph(); z.add_nodes_from(c)
                z.add_edges_from((a,b) for a in c for b,e in g[a].items()
                                 if b in c and h[b]==h[a]+e['w'])
                tight.extend(cyclic(z))
                print('potential range',min(h.values()),max(h.values()),'tight SCCs',list(map(len,tight)))
            cs=tight
        states={a for c in cs for a in c if len(a)==3}
        print('retained',len(states))
        assert len(states)==expected[k-1]
    assert not states
    print('EXCLUDED: no infinite physical cap for this exact calendar')

if __name__=='__main__': run()
