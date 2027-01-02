from collections import defaultdict, deque
import random

def rev(n,k): return int(str(n).zfill(k)[::-1])

def edge(p,q,e,k):
    D=10**k
    f=p+rev(q,k)+e
    g=f>=D
    qq=(q+rev(p,k))%D
    return (f//10 if g else f,qq),g,f

def ok(p,q,e,k):
    D=10**k
    _,_,f=edge(p,q,e,k)
    low=(q+rev(p,k))*pow(11,-1,D)%D
    high=f//11
    extra=high//(D//10)
    s=0
    for j in range(1,k):
        s+=low%10-high//10**(k-1-j)%10
        low//=10
        if (extra-s)%9 not in (0,1,2): return False
    return True

def full(N):
    L=len(str(N)); M=L-1
    K=N//11
    a=list(map(int,str(K).zfill(M)[::-1])); c=[0]
    for i in range(M+1): c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
    b=[0]; d=[]
    for i in range(M):
        t=a[i]+a[M-1-i]-9*c[M-i]+b[-1]
        b.append(t//10);d.append(t%10)
    nxt=N+int(str(N)[::-1]);assert nxt//11==sum(v*10**i for i,v in enumerate(d))+b[-1]*10**M
    return [b[i]+b[M-i] for i in range(M+1)],nxt

def audits():
    rng=random.Random(196); n=0
    for _ in range(30000):
        N=11*rng.randrange(1,10**rng.randrange(1,31)); L=len(str(N));T,N2=full(N)
        for k in range(1,min(L//2,8)+1):
            D=10**k;p=N//10**(L-k);q=N%D
            f=N2//10**(L-k);e=f-p-rev(q,k)
            assert e in (0,1)
            (pp,qq),g,_=edge(p,q,e,k)
            assert pp==N2//10**(len(str(N2))-k) and qq==N2%D
            assert ok(p,q,e,k)==all(t>=0 for t in T[1:k]);n+=1
    print('literal audits',n,flush=True)

def scc(adj):
    # independent implementation: iteratively trim first; then use iterative Kosaraju
    back=defaultdict(list)
    for v,edges in adj.items():
        for w,g in edges:back[w].append(v)
    live=set(adj); indeg={v:len(back[v]) for v in live};outdeg={v:len(adj[v]) for v in live}
    todo=deque(v for v in live if not indeg[v] or not outdeg[v])
    while todo:
        v=todo.popleft()
        if v not in live:continue
        live.remove(v)
        for w,g in adj[v]:
            if w in live:
                indeg[w]-=1
                if not indeg[w]:todo.append(w)
        for w in back[v]:
            if w in live:
                outdeg[w]-=1
                if not outdeg[w]:todo.append(w)
    seen=set();order=[]
    for v in live:
        if v in seen:continue
        seen.add(v);st=[(v,iter(adj[v]))]
        while st:
            w,it=st[-1]
            for z,g in it:
                if z in live and z not in seen:
                    seen.add(z);st.append((z,iter(adj[z])));break
            else:order.append(w);st.pop()
    comp={};groups=[]
    for v in reversed(order):
        if v in comp:continue
        i=len(groups);group=[];st=[v];comp[v]=i
        while st:
            w=st.pop();group.append(w)
            for z in back[w]:
                if z in live and z not in comp:
                    comp[z]=i;st.append(z)
        groups.append(group)
    good={comp[v] for v in live for w,g in adj[v] if g and w in live and comp[w]==comp[v]}
    return {v:i for v,i in comp.items() if i in good},len(live),len(good)

def graph():
    prev={(p,q):0 for p in range(1,10) for q in range(10)}
    for k in range(1,7):
        D=10**k;d=D//10
        states=prev if k==1 else {(10*p+a,q+b*d):i for (p,q),i in prev.items() for a in range(10) for b in range(10)}
        adj={v:[] for v in states}
        for (p,q),i in states.items():
            for e in (0,1):
                w,g,f=edge(p,q,e,k)
                if states.get(w)!=i or not ok(p,q,e,k):continue
                adj[p,q].append((w,g))
        prev,trim,ng=scc(adj)
        print(k,len(states),sum(map(len,adj.values())),trim,ng,len(prev),flush=True)
        if not prev:break
if __name__=='__main__':audits();graph()
