"""Exact decimal and full carry audit. No Lean proof or infinite seed claim."""
P=[5,2,4,18,13,4,4,9]
S=[9,15,14,0,5,0,6,9]
U=[15,10,9,8,3]
W=[0,1,0,0,0,1,0,0]
A=[0,0,1,1,1,0,1,0]
Z=[[15,10,9,8,3],[11,1,9,17,7],[1,3,11,7,15,17],[3,7,2,16,11,15],[7,14,5,13,4,11],[16,8,12,6,10,2],[6,15,11,9,7,3,12],[14,11,3,9,15,7,4],[3,8,9,10,15]]
def fold(n):
    d=list(map(int,str(n))); m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)],2*d[m] if len(d)%2 else None
def step(q,c):
    l=0; X=[]; L=[l]
    for x in q:
        l,v=divmod(x+l,10);X.append(v);L.append(l)
    if c is None:h=l;C=None
    else:h,C=divmod(c+l,10)
    Y=[];H=[h]
    for x in q[::-1]:
        h,v=divmod(x+h,10);Y.append(v);H.append(h)
    Y.reverse();H.reverse()
    if not h:return [x+y for x,y in zip(X,Y)],None if C is None else 2*C,h,L,H
    z=[x+y for x,y in zip(X,[1]+Y[:-1])]
    if C is None:return z,2*Y[-1],h,L,H
    return z+[C+Y[-1]],None,h,L,H
def seed(q):
    hi=[max(0,x-9) for x in q];lo=[x-y for x,y in zip(q,hi)];hi[0]=1;lo[0]-=1
    return int(''.join(map(str,hi+lo[::-1])))
def run(gaps):
    q=P[:];starts=[]
    for n in gaps[:-1]:
        q += [9]*n;starts.append(len(q));q+=U
    q+=[9]*gaps[-1]+S;c=None;n=seed(q);initial=n
    for t in range(17):
        assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
        assert q[0]==([5,10,1,2][t%4] if t<16 else 4)
        z=Z[t%8] if t<16 else U
        if 8<=t<16:z=[18-x for x in z]
        for i in starts:
            j=i+t//8
            assert q[j:j+len(z)]==z
            assert q[j-2:j]==[9,9] and q[j+len(z):j+len(z)+2]==[9,9]
        if t==16:break
        q,c,g,L,H=step(q,c);assert g==W[t%8]
        a=A[t%8]^(t//8)
        for i in starts:
            j=i+t//8
            assert (L[j],H[j])==(a,1-a)
            assert (L[j+len(z)],H[j+len(z)])==(a,1-a)
        n+=int(str(n)[::-1])
    return initial
if __name__=='__main__':
    from itertools import product
    num=0
    for k in range(1,5):
        for gaps in product(range(4,7),repeat=k+1):run(gaps);num+=1
    print(num,num*16,num*17)
    print('seed',run([4,4,4]))
