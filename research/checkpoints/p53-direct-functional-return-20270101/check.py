from random import Random
L=(1,0,0,1,0,1,0,1,1,0,1,0)
P=list(reversed([9,9,12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10]))
def norm(q,c=0):
    d=[]
    for x in q:c,y=divmod(x+c,10);d.append(y)
    return d,c
def fold(q):return [a+b for a,b in zip(q,q[::-1])]
def sym(h,c):return h+([] if c is None else [c])+h[::-1]
heads=[]
for t,p in enumerate(L):
    heads.append(P[:]);g=t%4==0;A,l=norm(P);B,h=norm(P[::-1],1-p);B=B[::-1]
    assert l==p and h==g and P[0]>0
    if g:assert B[-1]==9*p
    P=[a+b for a,b in zip(A,[1]+B[:-1] if g else B)]
assert P==heads[0]
assert all(any(x>=10 and x!=11 for x in H) for H in heads)
R=Random(196);ok=0;rejected=0
for _ in range(50000):
    t=R.randrange(24);p=L[t%12];g=t%4==0;k=R.randrange(1,15);w=R.randrange(1,25);ep=R.randrange(2)
    a=[R.randrange(19) for i in range(w)];c=2*R.randrange(10) if ep else None
    if g and ep and R.randrange(2):a[0]=9
    d,h=norm(sym(a,c),p)
    if h!=1-p or (g and ep and d[0]!=9*(1-p)):
        rejected+=1;continue
    if g and ep:d=d[1:]
    elif g:d=d+[9*p]
    n=fold(d);gain=int(g and ep)
    q=sym(heads[t%12]+[9]*k+a,c)
    # An independently constructed ordinary decimal integer whose folded row is q.
    half=q[:len(q)//2];lo=[max(0,x-9) for x in half];hi=[min(9,x) for x in half];digits=lo+([c//2] if ep else [])+hi[::-1]
    x=int(''.join(map(str,digits[::-1])));y=x+int(str(x)[::-1]);ys=str(y)
    assert ys!=ys[::-1]
    actual=fold(list(map(int,ys[::-1])))
    target=sym(heads[(t+1)%12]+[9]*(k+gain),None) # assemble full symmetric row with center cap
    H=heads[(t+1)%12]+[9]*(k+gain)
    assert actual==H+n+H[::-1]
    ok+=1
print('P53 head phases 12; physical integer controls',ok,'rejected boundary tests',rejected)
