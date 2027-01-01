from antiwall import *
from collections import deque
import json

def edges(state):
    q,k,L,R,h=state;p=len(q)
    for g in (0,1):
        u=cyclic(q);v=cyclic(q[::-1])[::-1]
        if not any(u[i]!=v[(i-g)%p] for i in range(p)):continue
        rows,(Q,nk)=phases(q,k,[g]);row=rows[0]
        if all(a==9 for a in Q):continue
        sh=row[-1];NR=(R+g-2*sh)%(2*p)
        assert all(Q[i]==Q[(NR-i)%p] for i in range(p))
        if NR%2==0:assert Q[(NR//2)%p]%2==0
        NL=step(row,L)
        for x in (0,1):
            if (h+x)//10!=g:continue
            nh=h%10+(1 if g else (h+x)%10)
            if nh==0:continue
            yield (Q,nk,NL,NR,nh),g,x

if __name__=='__main__':
    base=(7,10,10,7,2);nodes=[];idx={};arcs=[];todo=deque();cap=80000;W=10;dropped=0
    def add(s):
      if s in idx:return idx[s]
      if len(nodes)>=cap:return None
      i=len(nodes);idx[s]=i;nodes.append(s);arcs.append([]);todo.append(i);return i
    for k in (0,1):
      for rot in range(5):
        q=base[rot:]+base[:rot];R=(3-2*rot)%10
        for h in range(1,19):
          for L in [()]+[(a,) for a in range(19)]:add((q,k,canonical(q,k,L),R,h))
    while todo:
      i=todo.popleft()
      for s,g,x in edges(nodes[i]):
        if len(s[2])>W:dropped+=1;continue
        j=add(s)
        if j is None:dropped+=1;continue
        arcs[i].append((j,g,x))
    print('states',len(nodes),'arcs',sum(map(len,arcs)),'omitted',dropped)
    # prune sources and sinks; find directed cycle from retained vertices.
    back=[[] for _ in nodes];out=[len(a) for a in arcs];ind=[0]*len(nodes)
    for i,a in enumerate(arcs):
      for j,g,x in a:back[j].append(i);ind[j]+=1
    dead=[False]*len(nodes);Q=deque(i for i in range(len(nodes)) if not ind[i] or not out[i])
    while Q:
      i=Q.popleft()
      if dead[i]:continue
      dead[i]=True
      for j,g,x in arcs[i]:
        if not dead[j]:
          ind[j]-=1
          if not ind[j]:Q.append(j)
      for j in back[i]:
        if not dead[j]:
          out[j]-=1
          if not out[j]:Q.append(j)
    remain=[i for i in range(len(nodes)) if not dead[i]];print('retained',len(remain))
    if remain:
      seen={};path=[];i=remain[0]
      while i not in seen:
        seen[i]=len(path);j,g,x=next(e for e in arcs[i] if not dead[e[0]]);path.append((nodes[i],g,x));i=j
      cycle=path[seen[i]:];print('cycle',len(cycle),'growth',sum(g for s,g,x in cycle),'max defect',max(len(s[2]) for s,g,x in cycle));print(cycle)
      json.dump(cycle,open('cycle.json','w'))
