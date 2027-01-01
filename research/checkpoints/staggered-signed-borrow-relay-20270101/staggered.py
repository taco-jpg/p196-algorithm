"""Exact affine run reverse-add; candidate verifier, not a finite-horizon proof.
Lengths a*x+b*y+c on x,y>=0; least significant run first.
"""
Z=(0,0,0); ONE=(0,0,1); X=(1,0,0); Y=(0,1,0)
def plus(a,b): return tuple(i+j for i,j in zip(a,b))
def minus(a,b): return tuple(i-j for i,j in zip(a,b))
def const(k): return (0,0,k)
def sgn(a):
    if a==Z: return 0
    if min(a)>=0: return 1
    if max(a)<=0: return -1
    return None
def pos(a): return a[0]>=0 and a[1]>=0 and a[2]>0
class Split(Exception): pass
def emit(out,d,n):
    if n==Z:return
    if not pos(n):raise Split(('non-strict run',d,n))
    if out and out[-1][0]==d:out[-1]=(d,plus(out[-1][1],n))
    else:out.append((d,n))
def overlaps(w):
    i=j=0; a=w[0][1]; rev=w[::-1]; b=rev[0][1]
    while i<len(w) and j<len(w):
        cmp=sgn(minus(a,b))
        if cmp is None:raise Split(('ordering',a,b))
        n=a if cmp<=0 else b
        if not pos(n):raise Split(('overlap',n))
        yield w[i][0]+rev[j][0],n
        a=minus(a,n); b=minus(b,n)
        if a==Z:
            i+=1
            if i<len(w):a=w[i][1]
        if b==Z:
            j+=1
            if j<len(w):b=rev[j][1]
    assert i==j==len(w)
def folded(w):
    out=[]
    for s,n in overlaps(w):emit(out,s,n)
    return tuple(out)
def step(w):
    assert w[-1][0]!=0
    c=0;out=[]
    for s,n in overlaps(w):
        v=s+c;c=v//10;emit(out,v%10,ONE)
        v=s+c;assert c==v//10
        emit(out,v%10,minus(n,ONE))
    if c:emit(out,c,ONE)
    assert out[-1][0]!=0
    return tuple(out),c
def make(tokens):
    out=[]
    for t in tokens:
        if isinstance(t,str):
            for d in t:emit(out,int(d),ONE)
        else:emit(out,t[0],t[1])
    return tuple(reversed(out))
def fmt(w):return '|'.join(f'{d}^{n}' for d,n in reversed(w))
def inst(w,x,y):
    return int(''.join(str(d)*(a*x+b*y+c) for d,(a,b,c) in reversed(w)))
def safe(w):
    return any(a!=b or pos(minus(u,v)) or pos(minus(v,u))
               for (a,u),(b,v) in zip(w,reversed(w)))
def key(w,swap=False):
    return tuple((d,(b,a) if swap else (a,b), None if a or b else c)
                 for d,(a,b,c) in w)
def return_map(u,v,swap):
    if key(u,swap)!=key(v):return None
    dx=dy=None;equations=[]
    for (_, (a,b,c)),(_, (_,_,C)) in zip(u,v):
        equations.append((a,b,C-c))
        if (a,b)==(1,0):dx=C-c if dx is None else dx
        if (a,b)==(0,1):dy=C-c if dy is None else dy
    if dx is None or dy is None:return None
    if all(a*dx+b*dy==rhs for a,b,rhs in equations):return dx,dy
    return None
def seed(A,B,C,D,E,F,base=8):
    return make([str(A-1),(9,plus(X,const(base))),str(10-B),
                 (0,plus(Y,const(base))),str(C-1),(9,plus(Y,const(base))),
                 str(10-D),(0,plus(X,const(base))),str(E-1),str(10-F)])
def verify_numeric(w,v):
    for x,y in [(0,0),(1,3),(5,2)]:
        a=inst(w,x,y);assert a+int(str(a)[::-1])==inst(v,x,y)
def macro(w,clocks):
    if not safe(w):raise ValueError('source safety not certified')
    for j,expected in enumerate(clocks):
        v,c=step(w)
        if c!=expected:raise ValueError(('growth differs',j,c,expected))
        if not safe(v):raise ValueError(('safety not uniform',j+1))
        verify_numeric(w,v);w=v
    return w
def coalescent_contact(source,target,clocks,swap):
    if not safe(target):raise ValueError('target safety not certified')
    return return_map(folded(target),folded(macro(source,clocks)),swap)
if __name__=='__main__':
    w=seed(2,2,8,8,2,8)
    cal=[0,0,1,0,1,0,0,0,1];v=macro(w,cal)
    print('root:',fmt(w))
    print('actual calendar:',''.join(map(str,cal)))
    print('endpoint:',fmt(v))
    print('swap contact:',return_map(folded(w),folded(v),True))
