from random import Random

def carry(q,b):
    ds=[]
    for x in q:b,d=divmod(x+b,10);ds.append(d)
    return b,ds

def head(q,s):
    r=s//10;d=(s+r)%10;ns=2*d
    l,u=carry(q,0);g,v=carry(q[::-1],r);v=v[::-1]
    out=[a+b for a,b in zip(u,([1]+v) if g else v)]
    out.append((s+l)%10+((v[-1] if q else 1) if g else d))
    while out and out[-1]==ns:out.pop()
    return tuple(out),ns,g

def cap(q,c,s,g):
    r=s//10;d=(s+r)%10;ns=2*d
    z=(s,)+q+(() if c<0 else (c,))+q[::-1]+(s,)
    b,v=carry(z,r);assert b==r
    if g:v.append(d)
    m=len(v)//2;out=[v[i]+v[-1-i] for i in range(m)];cc=2*v[m] if len(v)%2 else -1
    while out and out[0]==ns:out.pop(0)
    return tuple(out),cc

def realize(q,c):
    a=[min(x,9) for x in q];b=[x-y for x,y in zip(q,a)]
    return int(''.join(map(str,a+([] if c<0 else [c//2])+b[::-1])))

def fold(n):
    a=list(map(int,str(n)));m=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(m)),2*a[m] if len(a)%2 else -1

def test():
    R=Random(1960123); count=0;maxadvance=0
    for _ in range(50000):
        s=R.choice([2,4,8,16,14,10,6,12]);p=tuple(R.randrange(19) for _ in range(R.randrange(1,25)));q=tuple(R.randrange(19) for _ in range(R.randrange(25)));c=R.choice([-1]+list(range(0,19,2)))
        if not p[0] or p[-1]==s or (q and q[0]==s):continue
        k=R.randrange(4,15); n=realize(p+(s,)*k+q,c);v=n+int(str(n)[::-1]);z,cc=fold(v);pp,ns,g=head(p,s);qq,ccc=cap(q,c,s,g);nk=len(z)-len(pp)-len(qq)
        assert g==len(str(v))-len(str(n)) and cc==ccc and nk>=1
        assert z==pp+(ns,)*nk+qq,(p,q,c,s,g,z,pp,qq,nk)
        if not g: assert len(pp)-len(p) in (0,1)
        else:
            d=(s+s//10)%10; m=0
            for a in reversed(p):
                if a not in (d,d+9):break
                m+=1
            assert len(pp)-len(p)==1-m,(s,p,pp,m)
        assert len(pp)-len(p)<=1
        assert nk==k+(len(z)-(len(p)+k+len(q)))-(len(pp)-len(p))-(len(qq)-len(q))
        count+=1
    print('physical head/internal-stock/cap direct integer decompositions:',count)
if __name__=='__main__':test()
