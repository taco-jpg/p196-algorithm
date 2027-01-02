from collections import Counter
cnt=Counter(); examples={}
for m in (1,2,3):
    p=10**m
    R=[int(str(i).zfill(m)[::-1]) for i in range(p)]
    for A in range(p//10,p):
        for C in range(p):
            if A%10==9 and C//(p//10)==9: continue
            H=A+R[C]+1; V=2*p-C-R[A]
            g=H>=p; b=V>p; T=(2*p if b else p)-V
            d=1 if g else 2 if b else 0
            if g: ap,cp,mp=H,(9-int(b))*p+T,m+1
            elif b: ap,cp,mp=10*H+9,8*p+T,m+1
            else: ap,cp,mp=H,T,m
            assert (ap-cp)%9==2
            cnt['cap residue']+=1
            for s in range(1,d+1):
                n=int(str(A)+'9'*s+str(C).zfill(m))
                w=n+int(str(n)[::-1]); ws=str(w)
                y=w+int(ws[::-1]); ys=str(y)
                assert ws!=ws[::-1]
                pal=ys==ys[::-1]
                q=[int(a)+int(z) for a,z in zip(ws,ws[::-1])]
                assert pal==(g and max(q)<=9),(n,w,y)
                cnt['contacts']+=1; cnt['pal' if pal else 'safe']+=1
                if not g and s==2:
                    z=y+int(ys[::-1]); zs=str(z)
                    assert zs!=zs[::-1],(n,w,y,z)
                    cnt['flat exact extra safe']+=1
                if pal and (A-C)%9==2: examples.setdefault(int(b),(n,w,y))
print(dict(cnt)); print('counterexamples to unconditional postcontact safety:',examples)
