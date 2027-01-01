"""Exact physical f4 contact certificate; no Lychrel existence claim."""
P=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]
W=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]

def step(q):
    c=0
    d=[]
    for x in q:
        c,y=divmod(x+c,10)
        d.append(y)
    if c:
        d.append(c)
    assert d[-1] and c in (0,1)
    return [a+b for a,b in zip(d,d[::-1])],c,d==d[::-1]

def value(q):
    return sum(x*10**i for i,x in enumerate(q))

def run_at(q,j):
    h=len(q)//2
    s=q[j]
    i,k=j,j+1
    while i and q[i-1]==s:
        i-=1
    while k<h and q[k]==s:
        k+=1
    return i,k,s

def pump(q,j,e):
    assert 0<j<len(q)//2 and q[j]==q[j-1]
    n=len(q)
    return q[:j]+[q[j]]*e+q[j:n-j]+[q[j]]*e+q[n-j:]

def certificate(a,b):
    h=P+[9]*a+W+[18]*b
    q=h+h[::-1]
    i,k,s=run_at(q,len(P))
    G=0
    for t in range(136):
        if s!=9:
            assert s==18
            return t,G,i,k-i,len(q)//2,len(q)%2
        assert k-i>=4
        j=(i+k)//2
        assert i+2<=j<=k-2
        out,g,pal=step(q)
        G+=g
        assert not pal and out==out[::-1]
        assert value(out)==value(q)+int(str(value(q))[::-1])
        for e in (1,7,31):
            pp,gg,pa=step(pump(q,j,e))
            assert gg==g and pp==pump(out,j,e) and pa==pal
        i,k,s=run_at(out,j)
        q=out
    raise AssertionError("missing conversion")

if __name__=="__main__":
    for a in (4,8,16,32,64,128):
        for b in range(3):
            expected=(123,31,52,a+29,a+119+b,1) if b<2 else (135,34,52,a+32,a+123,0)
            assert certificate(a,b)==expected
    print("Physical contact certificate PASS; all-width extension is the paper pumping identity.")
