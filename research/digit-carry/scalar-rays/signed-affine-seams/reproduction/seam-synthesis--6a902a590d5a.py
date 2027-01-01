"""Synthesize a new correlated stock direction from a recurring seam skeleton.
No prespecified proportional stock drift. Recheck the entire physical macro
symbolically in the new direction and only accept a genuine positive shift.
"""
from collections import Counter,defaultdict
from affine_seam import canonical,step,nonpal,roots
from seam_polynomial import exact_trace,poly,shift

def skeleton(w):return tuple((d,a!=0,b if a==0 else None) for d,a,b in w)

def candidate(old,new,N,T):
    # Choose a common n where all potentially growing stocks have nonnegative
    # physical differences. Each difference is an affine function of n.
    for (d,a,b),(e,c,f) in zip(old,new):
        assert d==e
        if c<a:return None
        if a==c and f<b:return None
        if c>a:N=max(N,(b-f+c-a-1)//(c-a))
    root=tuple((d,(c-a)*N+f-b,a*N+b) for (d,a,b),(e,c,f) in zip(old,new))
    if sum(a for d,a,b in root)<=0:return None
    rows,ns,cal,safe=exact_trace(root,T)
    expected=tuple((d,a,b+a) for d,a,b in root)
    if safe and len(cal)==T and rows[-1]==expected:
        assert poly(rows[-1])==shift(poly(root),1)
        return dict(root=root,threshold=max(ns),clocks=T,calendar=cal,rows=rows)
    return False

def scan(root,limit=160,maxruns=100):
    w,N=canonical(root);seen=defaultdict(list);cnt=Counter()
    for t in range(limit+1):
        safe=nonpal(w,N)
        if safe is None:return cnt,None
        N=safe
        k=skeleton(w)
        for s,old in seen[k]:
            cnt['skeleton_matches']+=1
            if old==w:continue
            res=candidate(old,w,N,t-s)
            if res is not None:cnt['nonnegative_drifts']+=1
            if res:return cnt,res
        seen[k].append((t,w))
        if len(w)>maxruns or t==limit:return cnt,None
        w,N,g=step(w,N)
    return cnt,None

if __name__=='__main__':
    total=Counter()
    for i,r in enumerate(roots(),1):
        c,ans=scan(r);total.update(c)
        if ans:print('CERTIFIED AFFINE RETURN',ans);break
    print('roots',i,'counts',dict(total),'found',bool(ans))
