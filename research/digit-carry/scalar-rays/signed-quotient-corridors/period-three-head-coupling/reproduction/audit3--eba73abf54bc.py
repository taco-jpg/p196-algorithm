import random
rng=random.Random(196)
valid=growth=safe=0
for _ in range(10000):
    B=[(rng.randrange(10),rng.randrange(10)) for _ in range(3)]
    p=[(rng.randrange(10),rng.randrange(10)) for _ in range(rng.randrange(1,6))]
    s=[(rng.randrange(10),rng.randrange(10)) for _ in range(rng.randrange(1,6))]
    w=p+B*40+s
    a=[x for x,y in w]+([rng.randrange(10)] if rng.randrange(2) else [])+[y for x,y in w[::-1]]
    M=len(a); K=int(''.join(map(str,a[::-1])));N=11*K
    if len(str(N))!=M+1:continue
    H=int(str(N)[::-1])//11; hp=list(map(int,str(H).zfill(M)[::-1]));K1=K+H;N1=11*K1
    assert N1==N+int(str(N)[::-1]); g=len(str(N1))-len(str(N));d=list(map(int,str(K1).zfill(M+g)[::-1]));
    c=[0];u=[0];b=[0]
    for i in range(M+1):c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
    for i in range(M):
        u.append((a[i]+hp[i]+u[-1])//10);b.append((a[i]+a[M-1-i]-9*c[M-i]+b[-1])//10)
    # Folded phase index at a known settled interior copy.
    j=len(p)+60
    x=[a[j+i] for i in range(3)];y=[a[M-1-j-i] for i in range(3)]
    l=[c[j+i] for i in range(3)];h=[c[M-1-j-i] for i in range(3)]
    U=[u[j+i] for i in range(3)];V=[u[M-1-j-i] for i in range(3)]
    X=[];Y=[];T=[]
    for i in range(3):
        assert l[(i+1)%3]==(x[i]+x[(i-1)%3]+l[i])//10
        assert h[(i-1)%3]==(y[i]+y[(i+1)%3]+h[i])//10
        P=x[i]+y[i]+h[(i-1)%3]-h[(i-2)%3];R=x[i]+y[i]+l[(i+1)%3]-l[(i+2)%3]
        assert U[(i+1)%3]==(P+U[i])//10
        assert V[(i-1)%3]==(R+V[i])//10
        X.append((P+U[i])%10);Y.append((R+V[i])%10)
        T.append(U[i]+V[(i-1)%3]-l[(i+1)%3]-h[(i-2)%3])
        assert T[-1]==b[j+i]+b[M-j-i]
    for i in range(3):
        assert X[i]==d[j+i] and Y[(i-g)%3]==d[M+g-1-j-i]
    valid+=1;growth+=g;safe+=all(t>=0 for t in T)
print('audits',valid,'growth',growth,'locally safe',safe)
