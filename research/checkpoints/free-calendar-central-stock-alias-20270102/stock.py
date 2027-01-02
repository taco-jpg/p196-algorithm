from itertools import product
from collections import Counter
import random, json

def norm(q,c=0):
    d=[]
    for x in q:
        c,y=divmod(x+c,10);d.append(y)
    return d,c

def step(q):
    d,g=norm(q)
    if g:d.append(g)
    return tuple(a+b for a,b in zip(d,d[::-1])),g,d

def controls():
    rng=random.Random(19620270102); counts=Counter()
    for _ in range(100000):
        s=rng.randrange(0,19,2);c=int(s>=10);u=[rng.randrange(1,19)]+[rng.randrange(19) for _ in range(rng.randrange(0,12))]
        if u[-1]==s or norm(u)[1]!=c:continue
        m=rng.randrange(2,40);q=tuple(u+[s]*m+u[::-1]);z,g,d=step(q);t=2*(s-9*c);a=len(u);j=a+g
        assert z[j:j+m-g]==(t,)*(m-g)
        assert z[j-1]!=t and z[len(z)-j]!=t
        n=int(''.join(map(str,d[::-1]))); rev=int(''.join(map(str,d)))
        dd,cc=norm(z);dd += [cc] if cc else []
        assert int(''.join(map(str,dd[::-1])))==n+rev
        assert len(z)%2==0 or z[len(z)//2]%2==0
        counts[(s,g)]+=1
    return {f'{s},{g}':n for (s,g),n in sorted(counts.items())}

def periodic(q):
    for c in (0,1):
        d,h=norm(q,c)
        if h!=c:continue
        carry=[c]
        for x in q:carry.append((x+carry[-1])//10)
        yield tuple(d),tuple(carry[:-1])

def aliases(q,r,C):
    p=len(q);out=[]
    for i,x in enumerate(q):
        j=(r-1-i)%p;b=C[i];h=C[j];l=C[(i+1)%p];v=C[(j+1)%p]
        target=2*x+b+h-10*(l+v)
        alt=[y for y in range(19) if y!=x and (y+b)//10==l and (y+b)%10+(y+h)%10==target]
        if alt:
            assert target==9
            out.append((i,x,alt[0]))
    return out

def states(p):
    for r in range(2*p):
        groups=[];seen=set();center=((r-1)//2)%p if r%2 else -1
        for i in range(p):
            if i in seen:continue
            j=(r-1-i)%p;groups.append((i,j));seen.update((i,j))
        for vals in product(*(range(0,19,2) if center in ij else range(19) for ij in groups)):
            q=[0]*p
            for (i,j),x in zip(groups,vals):q[i]=q[j]=x
            q=tuple(q)
            for d,C in periodic(q):yield (q,r,C),d

def graph(p):
    S=list(states(p));index={s:i for i,(s,d) in enumerate(S)};edges=[[] for _ in S];rev=[[] for _ in S];A=[]
    for i,((q,r,C),d) in enumerate(S):
        A.append(aliases(q,r,C))
        for g in (0,1):
            R=(r+g)%(2*p);Q=tuple(d[j]+d[(R-1-j)%p] for j in range(p))
            for _,CC in periodic(Q):
                j=index.get((Q,R,CC))
                assert j is not None
                edges[i].append((j,g));rev[j].append(i)
    seen=set();order=[]
    for i in range(len(S)):
        if i in seen:continue
        seen.add(i);stack=[(i,0)]
        while stack:
            u,k=stack[-1]
            if k==len(edges[u]):order.append(u);stack.pop();continue
            stack[-1]=(u,k+1);v,_=edges[u][k]
            if v not in seen:seen.add(v);stack.append((v,0))
    comp=[-1]*len(S);groups=[]
    for i in reversed(order):
        if comp[i]>=0:continue
        k=len(groups);group=[];stack=[i];comp[i]=k
        while stack:
            u=stack.pop();group.append(u)
            for v in rev[u]:
                if comp[v]<0:comp[v]=k;stack.append(v)
        groups.append(group)
    candidates=[];growing=0;alias_growth=0
    for k,grp in enumerate(groups):
        gg=[(i,j) for i in grp for j,g in edges[i] if g and comp[j]==k]
        aa=[(i,j) for i in grp for j,g in edges[i] if not g and comp[j]==k and A[i]]
        if gg:growing+=1
        if gg and aa:
            alias_growth+=1
            if len(candidates)<5:candidates.append({'size':len(grp),'growth':S[gg[0][0]][0],'alias':S[aa[0][0]][0],'aliasPositions':A[aa[0][0]],'state':S[aa[0][0]][0]})
    return {'p':p,'states':len(S),'edges':sum(map(len,edges)),'growingSCC':growing,'growingAliasSCC':alias_growth,'samples':candidates}

def physical_search():
    rng=random.Random(1960305);cnt=Counter();maxlife=0
    roots=[]
    for p in (3,4,5):
        for (q,r,C),d in states(p):
            if aliases(q,r,C) and len(set(q))>1:roots.append((q,r,C))
    def expand(q,r,H,extra):
        p=len(q);a=len(H);L=2*a+4*p+(r-2*a)%(2*p)+extra*2*p
        return tuple(H)+tuple(q[i%p] for i in range(a,L-a))+tuple(reversed(H))
    def transition(q,r,C,H,extra):
        p=len(q);a=len(H);row=expand(q,r,H,extra)
        if norm(H)[1]!=C[a%p]:return None
        z,g,d=step(row)
        if d==d[::-1]:return None
        R=(r+g)%(2*p);dd,_=norm(q,C[0]);Q=tuple(dd[i]+dd[(R-1-i)%p] for i in range(p));L=len(z)
        if z[L//2]!=Q[(L//2)%p]:return None
        b=L//2
        while b and z[b-1]==Q[(b-1)%p]:b-=1
        if L-2*b<2*p:return None
        HH=z[:b];carry=norm(HH)[1]
        poss=[CC for _,CC in periodic(Q) if CC[b%p]==carry]
        if not poss:return None
        return (Q,R,poss[0],HH),g, L-2*b-(len(row)-2*a)
    for trial in range(24000):
        q,r,C=roots[rng.randrange(len(roots))];p=len(q);a=rng.randrange(1,10)
        H=tuple([rng.randrange(1,19)]+[rng.randrange(19) for _ in range(a-1)])
        while H and H[-1]==q[(len(H)-1)%p]:H=H[:-1]
        if not H or norm(H)[1]!=C[len(H)%p]:continue
        state=(q,r,C,H);seen={};gain=0;cnt['guardValidRoots']+=1
        for t in range(180):
            if state in seen:
                cnt['returns']+=1
                if gain-seen[state][1]>0:
                    cnt['positiveReturns']+=1;print('CANDIDATE',state,seen[state],t,gain,flush=True);return dict(cnt)
                break
            seen[state]=(t,gain);a=len(state[3]);maxlife=max(maxlife,t)
            if a>34:cnt['widthExit']+=1;break
            x=transition(*state,0)
            if x is None:cnt['invalidOrShort']+=1;break
            y=transition(*state,1)
            if x!=y:cnt['expansionDisagreement']+=1;break
            cnt['matchedExpandedEdges']+=1
            state,g,dm=x;gain+=dm
            if dm>0:cnt['positiveStockSteps']+=1
        else:cnt['timeExit']+=1
    return {**dict(cnt),'maxLife':maxlife,'aliasRoots':len(roots),'trials':24000}

if __name__=='__main__':
    C=controls();print(json.dumps({'controls':sum(C.values()),'byPhase':C}),flush=True)
    for p in range(1,6):print(json.dumps(graph(p)),flush=True)
    print(json.dumps(physical_search()),flush=True)
