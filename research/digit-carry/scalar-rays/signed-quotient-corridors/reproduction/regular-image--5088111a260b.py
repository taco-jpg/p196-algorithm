"""Whole-word forward-image and induction checks, using exact paired transducer.
All automata have 100 pair symbols and 11 terminal choices; no prefix relaxation.
"""
from collections import deque,defaultdict
from functools import lru_cache
from pathlib import Path
from array import array
import sys,json

class DFA:
    def __init__(self,e,a,r=0):self.e=e;self.a=a;self.r=r
    @classmethod
    def read(cls,p):
        v=array('I');v.frombytes(Path(p).read_bytes());n,r=v[:2]
        assert len(v)==2+101*n
        return cls([tuple(v[3+101*i:103+101*i]) for i in range(n)],[v[2+101*i] for i in range(n)],r)
    def live(self):
        prev=[[] for _ in self.a]
        for i,row in enumerate(self.e):
            for j in set(row):prev[j].append(i)
        q=[i for i,m in enumerate(self.a) if m];seen=set(q)
        for j in q:
            for i in prev[j]:
                if i not in seen:seen.add(i);q.append(i)
        return seen
    def minimize(self):
        def groups(keys):
            tab={};g=[]
            for k in keys:g.append(tab.setdefault(k,len(tab)))
            return g,len(tab)
        g,k=groups(self.a)
        while True:
            h,l=groups((m,tuple(g[t] for t in r)) for m,r in zip(self.a,self.e))
            if l==k:
                reps=[0]*l
                for i,j in enumerate(h):reps[j]=i
                return DFA([tuple(h[t] for t in self.e[i]) for i in reps],[self.a[i] for i in reps],h[self.r])
            g,k=h,l
    def subset(self,b):
        q=[(self.r,b.r)];prev={q[0]:None}
        live=self.live()
        for x,y in q:
            bad=self.a[x]&~b.a[y]
            if bad:
                w=[];p=(x,y)
                while prev[p] is not None:
                    p,z=prev[p];w.append(z)
                w.reverse();return False,(w,(bad&-bad).bit_length()-1)
            for z,(u,v) in enumerate(zip(self.e[x],b.e[y])):
                p=u,v
                if u in live and p not in prev:prev[p]=((x,y),z);q.append(p)
        return True,None
    def sample(self):
        q=[self.r];prev={self.r:None}
        for x in q:
            if self.a[x]:
                w=[];p=x
                while prev[p] is not None:p,z=prev[p];w.append(z)
                return list(reversed(w)),(self.a[x]&-self.a[x]).bit_length()-1
            for z,y in enumerate(self.e[x]):
                if y not in prev:prev[y]=(x,z);q.append(y)
        return None
    def accepts(self,word):
        w,b=word;x=self.r
        for z in w:x=self.e[x][z]
        return bool(self.a[x]>>b&1)

def fold(K):
    m=len(str(11*K))-1;a=str(K).zfill(m)
    return [10*int(a[-1-i])+int(a[i]) for i in range(m//2)],int(a[m//2])+1 if m%2 else 0

def unfold(w):
    p,b=w;return int(''.join(str(x%10) for x in p)+(str(b-1) if b else '')+''.join(str(x//10) for x in reversed(p)))

def regex_family(prefix,cycle,suffix,bit):
    """NFA for exactly prefix cycle* suffix, then fixed terminal bit."""
    e=[];eps=[];a=[]
    def new():e.append(defaultdict(set));eps.append(set());a.append(0);return len(e)-1
    def path(start,w):
        for x in w:
            z=new();e[start][x].add(z);start=z
        return start
    start=new();p=path(start,prefix);q=path(p,cycle);eps[q].add(p);s=path(p,suffix);a[s]=1<<bit
    def close(v):
        q=list(v);s=set(q)
        for x in q:
            for y in eps[x]:
                if y not in s:s.add(y);q.append(y)
        return frozenset(s)
    q=[close([0])];ids={q[0]:0};rows=[];masks=[]
    for v in q:
        masks.append(0)
        for x in v:masks[-1]|=a[x]
        row=[]
        for x in range(100):
            w=close(y for p in v for y in e[p].get(x,()))
            if w not in ids:ids[w]=len(q);q.append(w)
            row.append(ids[w])
        rows.append(tuple(row))
    return DFA(rows,masks).minimize()

def periodic_ordinary(P,B,S,r0):
    # For r=r0+2s, once both outer halves are inside the periodic block,
    # two extra copies add one full pair period before the fixed suffix.
    assert r0>=1 and B and P and P[0]!='0'
    K=lambda r:int(P+B*r+S)
    w0,b0=fold(K(r0));w1,b1=fold(K(r0+2));w2,b2=fold(K(r0+4))
    pad=len(str(11*K(r0)))-1-len(str(K(r0)))
    off=max(len(P)+pad,len(S));p=len(B)
    assert off<=len(w0) and off+p<=len(w1) and b0==b1==b2
    pre=w0[:off];cyc=w1[off:off+p];suf=w0[off:]
    assert w1==pre+cyc+suf and w2==pre+cyc*2+suf
    return regex_family(pre,cyc,suf,b0),(pre,cyc,suf,b0)

def carry(a,b,c):return (a+b+c)//10
# lp,hp,cl,ct,bl,bh,growth,pending,charge,first
ROOTS=((0,0,0,0,0,0,0,0,False,True),(0,0,0,0,0,0,1,0,False,True),(0,0,0,0,0,1,1,1,False,True))
@lru_cache(maxsize=500000)
def edges(s,x):
    lp,hp,cl,ct,bl,bh,g,pending,ch,first=s;a,h=divmod(x,10);q=a+h;cl1=carry(a,lp,cl);out=[]
    for ct1 in (0,1):
        if carry(hp,h,ct1)!=ct or first and not 1<=h+ct1<=9:continue
        bl1,dl=divmod(q-9*ct1+bl,10)
        for bh1 in (-1,0,1):
            b,dh=divmod(q-9*cl1+bh1,10)
            if b!=bh or bl1+bh1<0:continue
            out.append(((a,h,cl1,ct1,bl1,bh1,g,dh if g else 0,ch or bool(cl1 or ct1),False),10*dl+(pending if g else dh)))
    return tuple(out)
@lru_cache(maxsize=500000)
def terminal(s,bit):
    lp,hp,cl,ct,bl,bh,g,pending,ch,first=s
    if first:return None
    if not bit:
        if ch and bl==bh and carry(hp,lp,cl)==ct:return None,pending+1 if g else 0
        return None
    x=bit-1;cl1=carry(x,lp,cl)
    if carry(hp,x,cl1)!=ct or not(ch or cl1):return None
    b,d=divmod(2*x-9*cl1+bl,10)
    if b!=bh:return None
    return (10*d+pending,0) if g else (None,d+1)

# A separate final NFA state -1 represents an extra final pair followed by even center.
@lru_cache(maxsize=500000)
def bitlist(mask):return tuple(i for i in range(11) if mask>>i&1)

def image(d,L0,cap=30000):
    live=d.live();l0live=L0.live();r=frozenset((s,d.r) for s in ROOTS)
    q=[(r,L0.r)];ids={q[0]:0};rows=[];masks=[]
    # Sparse source transitions avoid iterating dead input symbols.
    inedges=[tuple((x,t) for x,t in enumerate(row) if t in live) for row in d.e]
    for v,p in q:
        outs=defaultdict(set);mask=0
        for item in v:
            if item==-1:mask|=1;continue
            s,t=item
            for bit in bitlist(d.a[t]):
                z=terminal(s,bit)
                if z is None:continue
                x,b=z
                if x is None:mask|=1<<b
                else:outs[x].add(-1)
            for x,u in inedges[t]:
                for s1,y in edges(s,x):outs[y].add((s1,u))
        masks.append(mask&L0.a[p]);row=[]
        for x in range(100):
            p1=L0.e[p][x];w=frozenset(outs[x]) if p1 in l0live else frozenset()
            if not w:p1=L0.r # merge all dead subsets
            key=w,p1
            if key not in ids:
                if len(q)>=cap:raise RuntimeError('image cap')
                ids[key]=len(q);q.append(key)
            row.append(ids[key])
        rows.append(tuple(row))
    return DFA(rows,masks).minimize()


def run_family(P,B,S,r0,L0,L1,limit=100):
    d,regex=periodic_ordinary(P,B,S,r0);past=[];trace=[]
    ok,w=d.subset(L0)
    if not ok:return {'initial_invalid':unfold(w),'regex':regex}
    for t in range(limit):
        z={'t':t,'states':len(d.a),'sample':str(unfold(d.sample()))}
        trace.append(z)
        ok,w=d.subset(L1)
        if not ok:return {'failure':t,'counterexample':str(unfold(w)),'regex':regex,'trace':trace}
        for j,p in enumerate(past):
            if d.subset(p)[0]:return {'INVARIANT_RETURN':(j,t),'regex':regex,'trace':trace}
        past.append(d);d=image(d,L0)
        if d.sample() is None:raise AssertionError('image of nonempty safe family empty')
    return {'limit':limit,'regex':regex,'trace':trace}

if __name__=='__main__':
    p=Path(sys.argv[1] if len(sys.argv)>1 else '.')
    L0=DFA.read(p/'L0.bin');L1=DFA.read(p/'L1.bin')
    # Distinct periodic global candidates; both repetition parities.
    candidates=[('99','1269','12680'),('476','0726','0722'),('1','8010','8064'),('1','3','4449'),('90','0','684219')]
    for P,B,S in candidates:
        for r0 in (6,7):
            try:r=run_family(P,B,S,r0,L0,L1)
            except (RuntimeError,AssertionError) as e:r={'error':str(e)}
            print(json.dumps({'P':P,'B':B,'S':S,'r0':r0,'result':r}),flush=True)

# More than one independent pumping stock. Each tuple is (literal word, repeat).
# The literal and cycle boundaries may touch; NFA epsilon closure handles this exactly.
def multi_regex(segments,bit):
    e=[];eps=[];a=[]
    def new():e.append(defaultdict(set));eps.append(set());a.append(0);return len(e)-1
    p=new()
    for w,rep in segments:
        start=p
        for x in w:
            z=new();e[p][x].add(z);p=z
        if rep:eps[p].add(start);p=start
    a[p]=1<<bit
    def close(v):
        q=list(v);s=set(q)
        for x in q:
            for y in eps[x]:
                if y not in s:s.add(y);q.append(y)
        return frozenset(s)
    q=[close([0])];ids={q[0]:0};rows=[];masks=[]
    for v in q:
        m=0
        for x in v:m|=a[x]
        masks.append(m);row=[]
        for x in range(100):
            w=close(y for p in v for y in e[p].get(x,()))
            if w not in ids:ids[w]=len(q);q.append(w)
            row.append(ids[w])
        rows.append(tuple(row))
    return DFA(rows,masks).minimize()

def invariant_check(d,L0,L1):
    """A successful result is a mathematical finite-seed certificate, not a finite-time test."""
    seed=d.sample()
    if seed is None:return False,'empty'
    ok,w=d.subset(L1)
    if not ok:return False,('unsafe transition',unfold(w))
    e=image(d,L0);ok,w=e.subset(d)
    if not ok:return False,('not closed',unfold(w))
    return True,unfold(seed)
