import re, collections, functools, sys
def read(p):
    groups=[]
    for line in open(f'c{p}.log'):
        if line.startswith('G SCC:'): groups.append({})
        m=re.fullmatch(r'(\d+) ([\d,]+) center (\d+) F (-?\d+) G (-?\d+)\n',line)
        if m:
            a,w,c,f,g=m.groups();groups[-1][int(a)]=(tuple(map(int,w.rstrip(',').split(','))),int(c),int(f),int(g))
    return groups
def ports(w):
    p=len(w)
    for l in (0,1):
        ll=[l];u=[]
        for q in w:
            x=q+ll[-1];u.append(x%10);ll.append(x//10)
        if ll[-1]==l:break
    for h in (0,1):
        hh=[h];v=[]
        for q in w[::-1]:
            x=q+hh[-1];v.append(x%10);hh.append(x//10)
        if hh[-1]==h:break
    return ll[:-1],hh[::-1][:-1],u,v[::-1]
@functools.lru_cache(None)
def graph(w,g):
    p=len(w);l,h,u,v=ports(w)
    y=tuple(u[i]+v[(i-g)%p] for i in range(p))
    refs=[(i,l[(i+1)%p],h[(i+1)%p],u[(i+1)%p] if g else 0) for i in range(p)]
    @functools.lru_cache(None)
    def edges(s):
        i,L,H,U=s; ret=[]
        for q in range(19):
            for x in (0,1):
                if (q+x)//10!=L:continue
                a=(q+x)%10;b=(q+H)%10;Y=(q+H)//10
                out=(U+b if g else a+b)
                if out==y[(i+g)%p]:ret.append((q,((i-1)%p,x,Y,a if g else 0)))
        return ret
    pre=set(refs);todo=list(refs)
    for s in todo:
        for q,t in edges(s):
            if q==w[s[0]] and t not in pre:pre.add(t);todo.append(t)
    def maxrun(starts):
        reach=set(starts);todo=list(starts)
        for s in todo:
            for q,t in edges(s):
                if t not in reach:reach.add(t);todo.append(t)
        indeg=dict.fromkeys(reach,0)
        for s in reach:
            for q,t in edges(s):indeg[t]+=1
        queue=[s for s in reach if not indeg[s]];dist=dict.fromkeys(reach,0)
        for s in starts:dist[s]=1
        for s in queue:
            for q,t in edges(s):
                dist[t]=max(dist[t],dist[s]+1);indeg[t]-=1
                if not indeg[t]:queue.append(t)
        return None if len(queue)!=len(reach) else max(dist.values(),default=0)
    ans=[]
    for i in range(p):
        starts={t for s in pre if s[0]==i for q,t in edges(s) if q!=w[i]}
        ans.append(maxrun(starts))
    return tuple(ans),len(pre)
if __name__=='__main__':
    for p in (4,5):
        hist=collections.Counter();eh=collections.Counter();ex={};n=0
        for group in read(p):
            for a,(w,c,f,g) in group.items():
                for flag,b in enumerate((f,g)):
                    if b not in group:continue
                    n+=1;r,pre=graph(w,flag)
                    for v in r:hist[flag,v]+=1
                    key=(flag,None if None in r else max(r));eh[key]+=1
                    ex.setdefault(key,(a,b,w,r))
        print('period',p,'temporal edges',n,'phase histogram',sorted(hist.items(),key=str),'edge max histogram',sorted(eh.items(),key=str)); print('examples',ex)
