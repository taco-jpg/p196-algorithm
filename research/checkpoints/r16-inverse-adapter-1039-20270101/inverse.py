from itertools import product
from collections import defaultdict,deque
from functools import lru_cache
CAP=[((10,11),0),((0,3,2),-1),((1,6,4),-1),((3,12,8),-1),((8,4,17),-1),((18,12,12),16),((17,6,6),14),((14,13,13),8),((8,7),18),((18,15,16),-1),((17,12,14),-1),((15,6,10),-1),((10,14,1),-1),((0,6,6),2),((1,12,12),4),((4,5,5),10)]
G=(1,0,0,0)*4

def suffix(t,M=3):
 t%=16
 a,c=CAP[t];b,z=CAP[(t+8)%16]
 m=M-(0 if t%8==0 else 1 if t%8<=4 else 2)
 return a[::-1]+(9,)*m+b,z

def step(q,z,l,d,g):
 u=[];v=[0]*len(q)
 for a in q:l,y=divmod(a+l,10);u.append(y)
 if z<0:h,e=l,-1
 else:h,e=divmod(z+l,10)
 for i in reversed(range(len(q))):h,v[i]=divmod(q[i]+h,10)
 out=tuple(u[i]+(d if i==0 else v[i-1]) if g else u[i]+v[i] for i in range(len(q)))
 if g and z<0:cz=2*v[-1]
 elif g:out+=(e+v[-1],);cz=-1
 else:cz=2*e if z>=0 else -1
 return out,cz,h

# Encode 16 cut states in 44 bits: 2 per F, 6 per G.
# G: l | h<<1 | d<<2, F: l|h<<1.
OFF=tuple(sum(6 if g else 2 for g in G[:t]) for t in range(16))
def enc(t,l,h,d):return (l|h<<1|d<<2)<<OFF[t]
def dec(s,t):
 v=(s>>OFF[t])& (63 if G[t] else 3)
 return v&1,v>>1&1,v>>2

def collar_product(M=3):
 layers=[{():[0]}];edges=[]
 for t in range(16):
  row=suffix(t,M);target=suffix(t+1,M);a=int(t%8==4);dct=defaultdict(list);ee=[]
  for collar,paths in layers[-1].items():
   for l,d in product(range(2),range(10) if G[t] else [0]):
    y,c,h=step(collar+row[0],row[1],l,d,G[t]);n=len(collar)+a
    if y[n:]==target[0] and c==target[1]:
     b=y[:n];dct[b].extend(s|enc(t,l,h,d) for s in paths);ee.append((collar,(l,h,d),b))
  layers.append(dict(dct));edges.append(ee)
 return layers,edges

def write():
 layers,ee=collar_product(); term={s:w for w,paths in layers[-1].items() for s in paths}
 assert len(term)==15616
 with open('r16terminal.txt','w') as f:
  for s,w in sorted(term.items()):print(s,*w,file=f)
 print('terminal states',len(term))

if __name__=='__main__':write()

# One physical ordinary-column inverse. Right port = outgoing low, incoming
# high, outgoing delay. y is the *next* paired coefficient in this column.
def inverse_cell(right,y,g):
    lp,b,dp=right
    for q,l in product(range(19),range(2)):
        if (q+l)//10!=lp: continue
        u=(q+l)%10; h,v=divmod(q+b,10)
        if g:
            if v==dp and 0<=y-u<=9:yield q,(l,h,y-u)
        elif dp==0 and u+v==y:yield q,(l,h,0)

def inverse_column(right,y):
    def rec(t,a,s,positive):
        if t<0:
            yield a,s,positive
            return
        for q,(l,h,d) in inverse_cell(dec(right,t),a,G[t]):
            yield from rec(t-1,q,s|enc(t,l,h,d),positive and q>0)
    yield from rec(15,y,0,y>0)

def rootport():return sum(enc(t,0,g,g) for t,g in enumerate(G))

def invert_adapter(target):
    """Complete (potentially expensive) 16-clock predecessor generator.
    A target with fewer than two adapter cells has no predecessor in this
    glued phase. Only a common trace reaching the true head is accepted.
    Duplicate outputs, if any, are harmless. Width is reduced exactly two.
    """
    target=tuple(target)
    if len(target)<2 or any(not 0<=x<=18 for x in target):return
    layers,_=collar_product();roots=layers[-1].get(target[-2:],[])
    n=len(target)-2
    def rec(i,s,rev):
        if i<0:
            if s==rootport():yield tuple(reversed(rev))
            return
        for q,p,pos in inverse_column(s,target[i]):
            if i==0 and (not pos or p!=rootport()):continue
            yield from rec(i-1,p,rev+(q,))
    for s in roots:yield from rec(n-1,s,())

def fold(n):
    a=list(map(int,str(n)));m=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(m)),2*a[m] if len(a)%2 else -1

def realize(q,z):
    # Low/high split canonical, not automatically nonpal if every q=18/0.
    assert q and q[0]>0
    hi=[min(9,x) for x in q];lo=[x-y for x,y in zip(q,hi)]
    return int(''.join(map(str,hi+([] if z<0 else [z//2])+lo[::-1])))

def actual_macro(adapter,M=3):
    a=tuple(adapter);q,z=suffix(0,M);n=realize(a+q,z)
    for t in range(16):
        q,z=fold(n);n1=n+int(str(n)[::-1]);r,c=fold(n1)
        if int(len(str(n1))>len(str(n)))!=G[t]:return None
        b,bc=suffix(t+1,M);na=len(a)+int(t%8==4)
        if r[na:]!=b or c!=bc:return None
        # Independent exact carry replay.
        assert step(q,z,0,1,G[t])==(r,c,G[t])
        a=r[:na];n=n1
    return a

def audit():
    import random
    from collections import Counter
    rng=random.Random(196)
    layers,_=collar_product();base={s:w for w,paths in layers[-1].items() for s in paths}
    assert len(base)==15616 and len(layers[-1])==204
    for M in (4,7,20):
        alt,_=collar_product(M);assert alt==layers
    keep={w:p for w,p in layers[-1].items() if w[1]==0 or (w[1]==9 and w[0]>=9)}
    assert len(keep)==27 and sum(map(len,keep.values()))==3204
    # Check complete inverse relation against exhaustive forward local edges.
    edges=0
    for g in (0,1):
        relation=defaultdict(set)
        for q,l,b,d in product(range(19),range(2),range(2),range(10) if g else (0,)):
            lp,u=divmod(q+l,10);h,v=divmod(q+b,10)
            right=lp,b,v if g else 0;y=u+(d if g else v)
            relation[right,y].add((q,(l,h,d)));edges+=1
        for lp,b,dp,y in product(range(2),range(2),range(10) if g else (0,),range(19)):
            assert set(inverse_cell((lp,b,dp),y,g))==relation.get(((lp,b,dp),y),set())
    # Exhaustive ordinary decimal numbers 10..9999 verify the full folded step.
    for n in range(10,10000):
        q,z=fold(n);nn=n+int(str(n)[::-1]);g=int(len(str(nn))>len(str(n)))
        assert step(q,z,0,1,g)==(*fold(nn),g)
    # Test 16-column inverse on full actual carry-valid local histories.
    for _ in range(64):
        a=rng.randrange(19);a0=a;left=right=0;positive=a>0
        for t,g in enumerate(G):
            l,b=rng.randrange(2),rng.randrange(2);d=rng.randrange(10) if g else 0
            lp,u=divmod(a+l,10);h,v=divmod(a+b,10)
            left|=enc(t,l,h,d);right|=enc(t,lp,b,v if g else 0)
            a=u+(d if g else v);positive=positive and a>0
        assert (a0,left,positive) in inverse_column(right,a)
    # All 16 source phases possess an ordinary coefficient outside {0,11}
    # and an odd coefficient, the latter is a direct nonpal witness.
    for t in range(16):assert any(x%2 for x in suffix(t)[0])
    assert rootport() not in base # empty adapter cannot complete one lap
    print('R16_INVERSE_PASS',edges,'local edges;',9990,'whole integers;',64,'full inverse column replays')
    print('terminal histories',len(base),'guard pairs',len(layers[-1]),'next-lap-eligible',len(keep),sum(map(len,keep.values())))

if __name__=='__main__':audit()
