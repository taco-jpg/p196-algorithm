"""Exact arithmetic audit; not a Lean proof or an infinite orbit proof."""
def fold(n):
    s = list(map(int, str(n)))
    m = len(s)//2
    return [s[i]+s[-1-i] for i in range(m)], 2*s[m] if len(s)%2 else None

def folded_step(q,c):
    l=0; A=[]
    for x in q:
        l,a=divmod(x+l,10); A.append(a)
    if c is None: h=l; C=None
    else: h,C=divmod(c+l,10)
    B=[]
    for x in reversed(q):
        h,b=divmod(x+h,10); B.append(b)
    B.reverse()
    if h==0:
        return [a+b for a,b in zip(A,B)], None if C is None else 2*C, 0
    t=[a+b for a,b in zip(A,[1]+B[:-1])]
    if C is None: return t,2*B[-1],1
    return t+[C+B[-1]],None,1

def family(L,M):
    left=[1]+[0]*L+[8,2,10,17,4]
    q=left+[9]*M+[18-x for x in reversed(left)]
    hi=[max(0,x-9) for x in q]; lo=[x-h for x,h in zip(q,hi)]
    hi[0]=1;lo[0]-=1
    return int(''.join(map(str,hi+lo[::-1]))), q

# t=0..8: leading pair, left front displacement from start, gap length
# increment from start, left/right tips, true raw center (None=even).
EXPECTED=[(1,0,0,4,14,None),(2,0,0,10,8,None),
 (4,0,0,1,17,None),(8,0,0,4,14,None),
 (16,-1,2,4,14,None),(7,0,1,14,4,4),
 (14,-1,3,4,14,10),(5,0,2,14,4,None),
 (11,-1,4,4,14,None)]

def audit(L,M):
    n,q=family(L,M);c=None;x0=L+5;mid=x0+1+M//2
    clock=[]
    for t,expected in enumerate(EXPECTED):
        assert fold(n)==(q,c)
        assert str(n)!=str(n)[::-1]
        x=max(i for i in range(mid) if q[i]!=9)
        y=min(i for i in range(mid,len(q)) if q[i]!=9)
        assert (q[0],x-x0,y-x-1-M,q[x],q[y],c)==expected
        assert (q[x]<9<q[y]) or (q[y]<9<q[x])
        if t==6: assert q[x-2:x+1]==[15,7,4]
        if t==8: assert q[x-1:x+1]==[8,4]
        if t==8: break
        q,c,g=folded_step(q,c);clock.append(g)
        n=n+int(str(n)[::-1])
    assert clock==[0,0,0,0,1,0,1,0]

if __name__=='__main__':
    for L in range(24,41):
        for M in range(24,41):audit(L,M)
    print('OPP9_STACK_RECOVERY_PASS: 289 families, 2312 exact integer steps, 2601 nonpal rows')
