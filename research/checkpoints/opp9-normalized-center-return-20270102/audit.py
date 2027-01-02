"""Original decimal replay of an algebraically designed cap/stack renewal. No enumeration of caps."""
def comp(s): return ''.join(str(9-int(c)) for c in s)
def central(s,g):
    k=len(s);Q=10**k;v=int(s)+int(s[::-1])-Q
    assert 0<=v<Q
    z=str(v).zfill(k);r=0
    if g: return comp('0'+z),1,0
    while len(z)>=2 and int(z[0])+int(z[-1])==9:
        z=z[1:-1];r+=1
    assert len(z)>=2
    flip=int(int(z[0])+int(z[-1])<9)
    return comp(z) if flip else z,flip,r

def seed(L,M):
    q=[10,17,18]+[0]*L+[1,2,2]+[9]*M
    hi=[max(0,x-9) for x in q];lo=[x-y for x,y in zip(q,hi)]
    return int(''.join(map(str,hi))+'8438'+''.join(map(str,lo[::-1])))
# head, left/right tips, displacements, normalized real central digits
rows=[(10,2,16,0,0,'8438'),(1,12,6,1,0,'93213'),(3,4,14,1,0,'75547'),(7,18,0,0,1,'989'),(14,17,1,0,1,'978'),(5,7,11,1,1,'9142'),(11,16,2,1,1,'8438'),(2,6,12,2,1,'93213'),(4,14,4,2,1,'75547'),(8,0,18,1,2,'989'),(16,2,17,1,2,'978'),(7,12,7,2,2,'9142'),(15,4,16,2,2,'8438')]
cal='GFFFGF'*2

def audit(L,M):
    n=seed(L,M);x0=L+5;y0=x0+M+1;mid=(x0+y0)//2;pred=None
    for t,row in enumerate(rows):
        s=str(n);assert s!=s[::-1];q=[int(s[i])+int(s[-1-i]) for i in range(len(s)//2)]
        x=max(i for i in range(mid) if q[i]!=9);y=min(i for i in range(mid,len(q)) if q[i]!=9)
        assert (q[x]-9)*(q[y]-9)<0
        l=int(q[x]>9);C=s[y:len(s)-y];X=comp(C) if l else C
        assert (q[0],q[x],q[y],x-x0,y-y0,X)==row
        assert (int(C)+int(C[::-1])+l)//10**len(C)==1-l
        if pred is not None: assert pred==(X,l,y-oldy)
        if t==12: assert len(str(n+int(s[::-1])))==len(s)+1;break
        v=n+int(s[::-1]);g=len(str(v))-len(s);assert g==(cal[t]=='G')
        Y,f,r=central(X,g);pred=(Y,l^f,r);oldy=y;n=v

if __name__=='__main__':
    for L in range(24,41):
        for M in range(24,41):audit(L,M)
    # Scalar head obstruction, not a cap search: q1 after G is at most 10.
    for a in range(11):
        for b in range(2):
            if (a+b)//10==1 and a%10+(a+b)%10>=9:
                assert (a,b,a%10+(a+b)%10)==(9,1,9)
    print('CENTER_RETURN_PASS: 289 seeds, 3468 literal transitions, 3757 safe rows; scalar head gate passed')
