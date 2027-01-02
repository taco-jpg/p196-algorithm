"""Exact literal decimal checker; input layout from tenth_clock_skew_check.js.
Construct forward raw controls, rank repairs and literal rank-null skew pulse;
check the source and every actual edge in the two-clock chart.
"""
from math import gcd

def carry(q):
    c=[]; b=0
    for x in q:
        b=int(x+b>=10); c.append(b)
    return c

def add(a):
    out=[]; c=0
    for x,y in zip(a,reversed(a)):
        c,d=divmod(x+y+c,10); out.append(d)
    if c: out.append(c)
    assert out[-1]>0
    return out

def mul11(a):
    out=[]; c=0; prev=0
    for x in a+[0]:
        c,d=divmod(x+prev+c,10); out.append(d); prev=x
    if c:out.append(c)
    while out[-1]==0:out.pop()
    return out

def raw(a):return [x+y for x,y in zip(a,reversed(a))]
def res(a,e):
    Q=10**e-1; v=[0]*e
    for i,x in enumerate(a):v[i%e]+=x
    return sum(x*10**i for i,x in enumerate(v))%Q

def div_rank(a,e):
    Q=10**e-1; z=0; out=[]
    for hi in range(len(a),0,-e):
        lo=max(0,hi-e); k=hi-lo
        x=sum(a[lo+j]*10**j for j in range(k))
        digit,z=divmod(z*10**k+x,Q)
        assert digit<10**k
        out.extend(map(int,str(digit).zfill(k)))
    assert z==0
    while len(out)>1 and out[0]==0:out.pop(0)
    return out[::-1]

def layout(m=3,extra=False):
    slots=[]; L=0; lens=dict(C=7,A=2,B=3,D=4,H=6)
    def ap(w,label='',variant=''):
        nonlocal L
        slots.append((w,label,variant));L+=sum(lens[x] for x in w)
    def pad(r):
        r%=m
        if r==1:r+=m
        if r%2:ap('B');r-=3
        assert r>=0 and r%2==0
        if r:ap('A'*(r//2))
    def slot(r,w,label,variant):pad(r-L);ap(w,label,variant);ap('B')
    ap('CB');slot(m-2,'AA','d','D');slot(m-3,'H','pairedH','BB')
    slot(m-3,'AAA','a','BB');slot(m-3,'H','h','BB')
    slot(0,'AB','ab','BA');slot(m-3,'H','crtH','BB');pad(-L-7)
    if extra:ap('B')
    ap('C');assert L%m==0
    return slots,L

def source(N,extra):
    slots,L=layout(extra=extra);count=dict(d=55,pairedH=55,a=0,h=0,ab=0,crtH=0)
    U=''.join(''.join(v if label and j<count[label] else w for w,label,v in slots) for j in range(N))
    X={'C':'8420095','c':'5900248','A':'77','B':'838','D':'8448','H':'845548'}
    vi={'C':[5,4,4,1,9,9],'c':[9,9,1,4,4,5],'A':[1],'B':[4,4],'D':[5,9,5],'H':[6,0,2,0,6]}
    types=U+U[::-1].replace('C','c');V=[]
    for j,t in enumerate(types):
        if j==0:v=8
        else:
            q=2*(int(X[types[j-1]][-1])+int(X[t][0]))-18;v=q-9*(q>=10)
        V.extend([v]+vi[t])
    V.append(8);V[1]=V[-2]=4
    M7=mul11(V);M8=add(M7);M9=add(M8)
    assert len(M9)==2*N*L+3 and M9[-1]==9 and M9[0]==8
    assert res(M9,1)==0
    blocks={'C':('1219801','0980221'),'A':('11','11'),'B':('121','121'),'D':('1221','1221'),'H':('122221','122221')}
    low=''.join(blocks[t][0] for t in U);high=''.join(blocks[t][1] for t in U[::-1])
    n=list(map(int,low+high))
    for _ in range(7):
        assert n!=n[::-1] and res(n,3)==0
        n=add(n)
    assert n==M7 and res(n,3)==0
    return M9,L

def setraw(a,i,t):
    j=len(a)-1-i
    if 0<=a[i]+t<=9:a[i]+=t
    else:
        assert 0<=a[j]+t<=9;a[j]+=t

def split(a,i,t):
    j=len(a)-1-i;a[i]+=t;a[j]-=t
    assert 0<=a[i]<=9 and 0<=a[j]<=9

def midpoint(a,i):
    j=len(a)-1-i;q=a[i]+a[j];assert q in (13,14)
    a[i]=q//2;a[j]=q-a[i]

def reduced(a):
    q=raw(a); c=carry(q);return [x-9*y for x,y in zip(q,reversed(c))]

def digits(n,e):return [(n//10**j)%10 for j in range(e)]

def repair_forward(a,L,f,groups):
    U=len(a)-1;Q=10**f-1;D=reduced(a);assert res(D,1)==0
    axis=U%f;g=gcd(Q,99);assert all(len(v)>=135 for v in groups)
    mod0=res(D,f); correction=0
    if f%2==0:
        j=0;F=(pow(10,j,11)+pow(10,(axis-j)%f,11))%11
        k=(-mod0*pow(9*F,-1,11))%11
        if k>5:k-=11
        correction=9*k;left=correction
        for i in groups[j][90:135]:
            t=max(-1,min(1,left));setraw(a,i,t);left-=t
        assert left==0
    D=reduced(a);r=res(D,f);assert r%g==0
    R=Q//g
    K=(r//g*pow(99//g,-1,R))%R if R>1 else 0
    kd=digits(K,f)
    for j in range(f):
        u=kd[(axis-j)%f]-10*kd[(axis-j-1)%f]
        for i in groups[j][:90]:
            t=max(-1,min(1,u));setraw(a,i,t);u-=t
        assert u==0
    D=reduced(a);assert res(D,f)==0
    return correction

def repair_source(a,L,e,N):
    assert e%2==1 and gcd(L,e)==1
    groups=[[] for _ in range(e)];U=len(a)-1;Q=10**e-1;axis=U%e
    for j in range(1,N):
        i=j*L;g=groups[i%e]
        if len(g)<45:g.append(i);midpoint(a,i)
    assert all(len(g)==45 for g in groups)
    r=res(a,e);g=gcd(Q,99);assert r%g==0
    R=Q//g;K=(-r//g*pow(99//g,-1,R))%R if R>1 else 0;kd=digits(K,e)
    for j in range(e):
        u=kd[(axis-j)%e]-10*kd[(axis-j-1)%e]
        for i in groups[j]:
            t=max(-2,min(2,u));split(a,i,t);u-=t
        assert u==0
    assert res(a,e)==0

def full(a,L,N,e,f):
    assert gcd(L,f)==gcd(L,e)==1 and e%2==1 and f>e and f>=7
    U=len(a)-1;w=U+1
    def pos(j):return j*L+2
    q0=raw(a)
    for j in range(1,N):
        p=j*L;assert q0[p] in (13,14) and q0[p+1:p+6]==[10,15,16,0,8]
    groups=[[] for _ in range(f)]
    for j in range(1,135*f+1):groups[pos(j)%f].append(pos(j))
    correction=repair_forward(a,L,f,groups)
    repair_source(a,L,e,N)
    D=reduced(a);M10=add(a);M11=add(M10);assert M11==mul11(D)
    assert len(M10)==len(M11)==w+1 and all(x!=x[::-1] for x in [a,M10,M11])
    assert res(M11,f)==0 and res(a,e)==0
    H=div_rank(M11,f); assert len(H)==w+1-f
    assert H[:5]==[2,6,7,0,8] and H[-5:][::-1]==[9,4,1,8,2]
    j0=146*f+1;j1=j0+f; i,j=pos(j0),pos(j1);J=(j-i)//f
    d=0
    while 10**(2+d)<=506*J:d+=1
    assert 2*d+3<=f and J==L and j1+11*f<N
    d0=d+1;V=U-f;B=2+2*d
    lower_starts=[i+k*f-d0 for k in range(J)]
    upper_starts=[V-(x+f-1) for x in lower_starts]
    lpos=[i+k*f for k in range(J)]
    upos=[V-x for x in lpos]
    def val(a,s,k):return sum(a[s+t]*10**t for t in range(k))
    events=[]
    for start,p,lam,rev in [(x,p,-11,False) for x,p in zip(lower_starts,lpos)]+[(x,p,11,True) for x,p in zip(upper_starts,upos)]:
        t=p-d-start; assert t>=0 and t+B<=f
        v=val(H,start,f)
        for c in range(-11,12):
            z=lam*10**d; lo,hi=(0,-z) if z<0 else (10**B-z,10**B)
            events.append((rev,10**(t+B),(lo*10**t-v-c)%(10**(t+B)),(hi-lo)*10**t))
    def floorsum(n,m,a,b):
        ans=0
        while True:
            if a>=m or a<0:q,a=divmod(a,m);ans+=(n-1)*n*q//2
            if b>=m or b<0:q,b=divmod(b,m);ans+=n*q
            y=a*n+b
            if y<m:return ans
            n,b=divmod(y,m);m,a=a,m
    def bad_count(n,m,a,b,start,length):
        b-=start
        return n-(floorsum(n,m,a,b+m-length)-floorsum(n,m,a,b))
    def reverse_pad(x,k):return int(str(x).zfill(k)[::-1]) if k else 0
    def prefix_bad(pref,k):
        n=10**(f-k);rp=reverse_pad(pref,k);total=0
        for rev,m,s,le in events:
            if rev:aa=-11*10**k;bb=-11*rp
            else:aa=11;bb=11*pref*n
            total+=bad_count(n,m,aa,bb,s,le)
            if total>=n:return total
        return total
    assert prefix_bad(0,0)<10**f
    K=0
    for k in range(1,f+1):
        for digit in (range(5,10) if k==1 else range(10)):
            v=10*K+digit
            if prefix_bad(v,k)<10**(f-k):K=v;break
        else:raise AssertionError('prefix partition')
    left=[[] for _ in range(f)];right=[[] for _ in range(f)]
    for k in range(j0-10*f,j0-f):left[pos(k)%f].append(pos(k))
    for k in range(j1+f,j1+10*f):right[pos(k)%f].append(pos(k))
    start0=lower_starts[0]
    for t,digit in enumerate(digits(K,f)):
        phase=(start0+t)%f
        for x,y in zip(left[phase][:digit],right[phase][:digit]):
            setraw(a,x,-1);setraw(a,y,1)
    repair_source(a,L,e,N)
    D0=reduced(a);M10a=add(a);M11a=add(M10a);H0=div_rank(M11a,f)
    assert M11a==mul11(D0) and res(D0,f)==0
    assert len(H0)==len(H)
    a2=a[:];setraw(a2,i,1);setraw(a2,j,-1);repair_source(a2,L,e,N)
    D2=reduced(a2);M10b=add(a2);M11b=add(M10b);H2=div_rank(M11b,f)
    assert M11b==mul11(D2) and res(D2,f)==0 and res(a2,e)==0
    assert len(M10b)==len(M11b)==w+1 and len(H2)==len(H0)
    assert all(x!=x[::-1] for x in [a,M10a,M11a,a2,M10b,M11b])
    assert M11a!=M11b and raw(M11a)!=raw(M11b)
    mask=set()
    for p,lam in [(p,-11) for p in lpos]+[(p,11) for p in upos]:
        st=p-d;v=val(H0,st,B);z=v+lam*10**d
        assert 0<=z<10**B and val(H2,st,B)==z
        mask.update(range(st,st+B))
    assert all(x==y or k in mask for k,(x,y) in enumerate(zip(H0,H2)))
    assert any(H0[k]-H0[-1-k]!=H2[k]-H2[-1-k] for k in range(len(H0)//2))
    qA,qB=raw(M11a),raw(M11b)
    assert qB[i]==qA[i]+2 and qB[i+1]==qA[i+1]+2
    assert qB[j]==qA[j]-2 and qB[j+1]==qA[j+1]-2
    return dict(L=L,N=N,e=e,f=f,width=w,next_width=w+1,J=J,d=d,offset=K,even_correction=correction,skew_pairs=sum(H0[k]-H0[-1-k]!=H2[k]-H2[-1-k] for k in range(len(H0)//2)),source_and_target_rank_ok=True)

if __name__=='__main__':
    for N,extra,e,f in [(1998,False,5,11),(1998,True,7,10)]:
        a,L=source(N,extra);print(full(a,L,N,e,f),flush=True)
