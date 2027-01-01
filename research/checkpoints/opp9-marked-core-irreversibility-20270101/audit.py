"""Original decimal reverse-add; exact marked homogeneous loop audit."""
def fold(n):
    s=list(map(int,str(n))); m=len(s)//2
    return [s[i]+s[-1-i] for i in range(m)], 2*s[m] if len(s)%2 else None

def step(q,c):
    l=0; A=[]; L=[0]
    for x in q:
        l,a=divmod(x+l,10); A.append(a); L.append(l)
    if c is None: h=l; C=None
    else: h,C=divmod(c+l,10)
    B=[]; H=[h]
    for x in reversed(q):
        h,b=divmod(x+h,10); B.append(b); H.append(h)
    B.reverse(); H.reverse()
    if not h: Q=[a+b for a,b in zip(A,B)]; C=None if C is None else 2*C
    else:
        Q=[a+b for a,b in zip(A,[1]+B[:-1])]
        if C is None: C=2*B[-1]
        else: Q.append(C+B[-1]); C=None
    return Q,C,h,L,H,A,B

def family(name,M):
    if name=='FFFF':
        p=[1]+[0]*24+[8,2,10,17,4]; s=[18-x for x in reversed(p)]
    elif name=='CBB':
        p=[11]+[0]*24+[1,6,9,4]; s=[18-x for x in reversed([0]*24+[7,1,4])]
    else: raise ValueError(name)
    q=p+[9]*M+s; hi=[min(9,x) for x in q]; lo=[x-a for x,a in zip(q,hi)]
    return q,None,len(p)+M//2,int(''.join(map(str,hi+lo[::-1])))

def audit(name,M,loss,delta):
    q,c,j,n=family(name,M)
    for t in range(loss+1):
        assert fold(n)==(q,c)
        assert str(n)!=str(n)[::-1]
        r=q[j]; i=j; k=j+1
        while i>0 and q[i-1]==r: i-=1
        while k<len(q) and q[k]==r: k+=1
        assert r==9 and k-i>=3
        j=i+(k-i)//2
        Q,C,g,L,H,A,B=step(q,c)
        assert L[j]==L[j+1] and H[j]==H[j+1]
        assert not g or B[j-1]==B[j]
        assert (L[j]!=H[j])==(t<loss)
        assert Q[j]==(9 if t<loss else 18)
        if t==loss:
            assert k-i==M+delta and (L[j],H[j])==(0,0)
        for extra in (1,7):
            z=q[:j]+[9]*extra+q[j:]; Z,D,b,*_=step(z,c)
            assert (Z,D,b)==(Q[:j]+[Q[j]]*extra+Q[j:],C,g)
        n+=int(str(n)[::-1]); q,c=Q,C
    assert fold(n)==(q,c)
    return loss+1

if __name__=='__main__':
    steps=0
    for name,base,loss,delta in [('FFFF',128,148,-49),('CBB',24,28,-5)]:
        for M in (base,base+1,base+17,base+128): steps+=audit(name,M,loss,delta)
        print(name,'diagonal at',loss,'source run length M',delta,'all tested exact')
    print('DIRECT STEPS',steps,'INSERTION CHECKS',2*steps)
