import random
R=random.Random(19620270101)
def step(q,c):
    n=int(''.join(str(min(x,9)) for x in q)+('' if c<0 else str(c))+''.join(str(max(x-9,0)) for x in q[::-1]))
    z=str(n+int(str(n)[::-1]));m=len(z)//2
    pairs=[(int(z[-i-1]),int(z[i])) for i in range(m)]
    return pairs,int(z[m]) if len(z)%2 else -1,len(z)-len(str(n)),z==z[::-1],int(z)
def fold(p):return [a+b for a,b in p]
def inflate(q,pos,counts):
    o=q[:];shift=0
    for p,d in zip(pos,counts):
        i=p+2+shift;o[i:i]=[o[i]]*d;shift+=d
    return o
def charge(q,c):return (sum((-1)**i*x for i,x in enumerate(q))+(-1)**len(q)*c)%11
def gate(q,p):return (2*sum((-1)**i*q[i] for i in range(p))+(-1)**p*q[p])%11==0
N=25000;checks=0;merged=0;oddgate=0;center=0;growth=0;bad=0;scalar=0
for tr in range(N):
    q=[R.randrange(1,19)];pos=[]
    for j in range(R.randint(1,5)):
        q.extend(R.randrange(19) for _ in range(R.randrange(0,8)))
        s=R.randrange(19)
        if q[-1]==s:q.append((s+1)%19)
        pos.append(len(q));q.extend([s]*4)
        if j<4 or R.randrange(2):q.append((s+1)%19)
    c=R.randrange(-1,10);p,c2,g,pal,n=step(q,c);f=fold(p)
    for j,i in enumerate(pos):
        s=q[i];x=f[i+2]
        if s!=9:
            assert x==2*((s+s//10)%10);scalar+=1
        else:assert x in (0,9,18)
    d=[R.randrange(0,30) for _ in pos];P,C,G,PAL,N2=step(inflate(q,pos,d),c)
    expected=p[:];shift=0
    for i,k in zip(pos,d):
        j=i+2+shift;expected[j:j]=[expected[j]]*k;shift+=k
    assert (expected,c2,g,pal)==(P,C,G,PAL)
    checks+=1;center+=c2>=0;growth+=g;bad+=pal
    if c2>=0 and n%11==0 and N2%11==0:
        # When prior input even the output is divisible by 11 for ALL independent inflations.
        if c<0:
            assert charge(f,c2)==0
            for i in pos:
                assert gate(f,i+2);oddgate+=1
    # Check charge gates independently for arbitrary odd rows through a two-step transition after an even row.
    if c<0:
        f2,c3,g2,pal2,n3=step(f,c2)
        assert n3%11==0
        if c3>=0:assert charge(fold(f2),c3)==0
    bounds=[]
    for i in pos:
        j=i+2;a=j;b=j+1
        while a and f[a-1]==f[j]:a-=1
        while b<len(f) and f[b]==f[j]:b+=1
        bounds.append((a,b))
    if len(set(bounds))<len(bounds):merged+=1
print(dict(trials=N,exact_digit_pair_inflation=checks,output_odd=center,overflow=growth,palindrome=bad,non9_scalar=scalar,merged=merged,odd_cut_gates=oddgate))
