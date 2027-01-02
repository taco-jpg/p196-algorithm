"""Literal decimal audit of a specified balanced front renewal, not seed enumeration."""
def fold(n):
    s=list(map(int,str(n))); m=len(s)//2
    return [s[i]+s[-1-i] for i in range(m)],2*s[m] if len(s)%2 else None

def step(q,c):
    l=0; A=[]
    for x in q: l,a=divmod(x+l,10); A.append(a)
    if c is None: h=l; C=None
    else: h,C=divmod(c+l,10)
    B=[]
    for x in reversed(q): h,b=divmod(x+h,10); B.append(b)
    B.reverse()
    if not h: return [a+b for a,b in zip(A,B)],None if C is None else 2*C,0
    t=[a+b for a,b in zip(A,[1]+B[:-1])]
    return (t,2*B[-1],1) if C is None else (t+[C+B[-1]],None,1)

def family(L,M):
    p=[1]+[0]*L+[2,7,8,17,4]; q=p+[9]*M+[18-x for x in p[::-1]]
    hi=[max(0,x-9) for x in q]; lo=[x-h for x,h in zip(q,hi)]
    hi[0]=1; lo[0]-=1
    return int(''.join(map(str,hi+lo[::-1]))),q

# t=0..19: head, x-x0, y-y0, gap-M, folded width growth, left/right tips, true raw center.
EXPECTED=[(1,0,0,0,0,4,14,None),(2,0,0,0,0,10,8,None),
(4,0,0,0,0,1,17,None),(8,0,0,0,0,4,14,None),
(16,-1,1,2,0,3,15,None),(7,0,1,1,0,13,5,4),
(14,0,1,1,0,7,11,10),(5,1,1,0,1,17,1,None),
(11,1,1,0,1,14,4,None),(2,2,1,-1,1,4,14,18),
(4,2,1,-1,1,10,8,18),(8,2,1,-1,1,0,18,18),
(16,2,1,-1,1,1,17,16),(7,3,1,-2,2,11,7,None),
(15,3,1,-2,2,2,16,None),(6,4,1,-3,2,12,6,12),
(12,4,1,-3,2,4,14,4),(3,5,1,-4,3,14,4,None),
(6,3,3,0,3,12,6,None),(13,3,3,0,3,4,14,None)]
CAL='FFFFGFGFGFFFGFGFGFF'

def audit(L,M):
    n,q=family(L,M); c=None; x0=L+5; y0=x0+M+1; mid=x0+1+M//2; m0=len(q)
    cal=''; rl=rr=G=0; oldx=x0; oldy=y0
    for t,expected in enumerate(EXPECTED):
        assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
        x=max(i for i in range(mid) if q[i]!=9)
        y=min(i for i in range(mid,len(q)) if q[i]!=9)
        assert (q[0],x-x0,y-y0,y-x-1-M,len(q)-m0,q[x],q[y],c)==expected
        assert q[x]+q[y]==18 and q[x]!=9
        if t:
            if cal[-1]=='G':
                assert (x-oldx,y-oldy)==(1,0); G+=1
            else:
                assert x<=oldx and y>=oldy; rl+=oldx-x; rr+=y-oldy
        oldx=x; oldy=y
        assert x==x0+G-rl and y==y0+rr
        assert len(q)==m0+G//2 and y-x-1==M-G+rl+rr
        assert 2*(len(q)-1-y)+(y-x-1)+(c is not None)==2*(m0-1-y0)+M+rl-rr
        if t==8: assert q[x-4:x+1]==[10,5,7,15,14] and rl==rr==1
        if t==19: assert q[x-4:x+1]==[11,9,9,6,4] and rl==rr==3
        if t<19:
            q,c,g=step(q,c); cal+='G' if g else 'F'; n+=int(str(n)[::-1])
    assert cal==CAL

if __name__=='__main__':
    for L in range(64,81):
        for M in range(64,81):audit(L,M)
    print('BALANCED_OPP9_PASS: 289 families, 5491 literal transitions, 5780 safe rows')
