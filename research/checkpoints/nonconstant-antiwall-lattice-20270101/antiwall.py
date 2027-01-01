from itertools import product
from random import Random
from collections import Counter

def normalize(q, c=0):
    out=[]
    for a in q:
        c,b=divmod(a+c,10);out.append(b)
    return out,c

def cyclic(q):
    assert any(a!=9 for a in q)
    return tuple(normalize(q,normalize(q)[1])[0])

def ring(q,g):
    u=cyclic(q);v=cyclic(q[::-1])[::-1]
    return tuple(u[i]+v[(i-g)%len(q)] for i in range(len(q)))

def phases(q,axis,clocks):
    rows=[];q=tuple(q)
    for g in clocks:
        Q=ring(q,g);shift=(axis+g)//2;na=(axis+g)%2
        R=Q[shift:]+Q[:shift]
        rows.append((q,axis,g,R,na,shift));q,axis=R,na
    return rows,(q,axis)

def canonical(q,k,L):
    # L holds the finite last part of the strictly left half, ending at k-1.
    start=k-len(L);j=0
    while j<len(L) and L[j]==q[(start+j)%len(q)]:j+=1
    return tuple(L[j:])

def wall_at(q,k,L,i):
    if 2*i==k:return 9
    if 2*i>k:return 18-wall_at(q,k,L,k-i)
    return L[i-(k-len(L))] if i>=k-len(L) else q[i%len(q)]

def step(row,L):
    q,k,g,R,nk,shift=row;p=len(q)
    start=k-len(L)-2*p-3;end=k-start
    w=[wall_at(q,k,L,i) for i in range(start,end+1)]
    u,_=normalize(w);v,_=normalize(w[::-1]);v=v[::-1]
    a=start+p+1;b=(k+g+1)//2
    result=tuple(u[i-start]+v[i-g-start] for i in range(a,b))
    # First output below the retained interval is guaranteed periodic by reset.
    assert a-shift==nk-len(result)
    return canonical(R,nk,result)

def path(rows,L,limit=200,cap=140):
    seen={};history=[]
    for t in range(limit):
        k=t%len(rows);state=k,L
        if state in seen:return ('cycle',seen[state],t,history)
        if len(L)>cap:return ('cap',t,t,history)
        seen[state]=t;history.append(L)
        L=step(rows[k],L)
    return ('limit',limit,limit,history)

if __name__=='__main__':
    base=(7,10,10,7,2);clocks=(0,1)*10
    allcycles={};counts=Counter();longest=0; rng=Random(196)
    for axis in (0,1):
      for rot in range(5):
        q=base[rot:]+base[:rot];rows,end=phases(q,axis,clocks);assert end==(q,axis)
        # Caches cover identical forward histories, without assuming finite width.
        visited={}
        for width in range(3):
          for L in product(range(19),repeat=width):
            L=canonical(q,axis,L)
            state=(0,L);trail=[];local={};status=None
            for t in range(160):
              if state in local:
                status='cycle'; cyc=trail[local[state]:]; key=(axis,rot,min(cyc));allcycles[key]=cyc;break
              if state in visited:status=visited[state];break
              if len(state[1])>70:status='cap';break
              local[state]=len(trail);trail.append(state)
              i,L=state;state=((i+1)%20,step(rows[i],L))
            if status is None:status='limit'
            for s in trail:visited[s]=status
            counts[status]+=1;longest=max(longest,len(trail))
        print('axis',axis,'rotation',rot,'memo',len(visited),'cycles',len(allcycles),'counts',dict(counts),flush=True)
    print('total',dict(counts),'longest new trajectory',longest,flush=True)
    for (axis,rot,key),cyc in allcycles.items():print('CYCLE',axis,rot,cyc)
