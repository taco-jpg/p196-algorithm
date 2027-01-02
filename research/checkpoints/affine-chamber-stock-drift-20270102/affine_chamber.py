import random, numpy as np
from collections import Counter
P=[ord(c)-48 for c in '15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>']
W=[ord(c)-48 for c in '4528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=A']
def push(r,x,n):
    if r and r[-1][0]==x:r[-1]=(x,r[-1][1]+n)
    else:r.append((x,n))
def encode(a):
    r=[]
    for x in a:push(r,x,1)
    return r
def transform(q,one,value,require):
    d=[]; c=0
    for x,n in q:
        v=x+c;push(d,v%10,one);c=v//10
        z=value(n)
        if z==1:require(n-one,True)
        else:
            require(n-2*one,False);v=x+c;assert v//10==c;push(d,v%10,n-one)
    if c:push(d,c,one)
    # Actual palindrome test; for symbolic paths preserve an unequal pair.
    pal=True
    for (x,a),(y,b) in zip(d,d[::-1]):
        if x!=y:pal=False;break
        delta=value(a-b)
        if delta:
            require((a-b if delta>0 else b-a)-one,False);pal=False;break
    r=[];i=0;j=len(d)-1;a=d[i][1];b=d[j][1]
    while i<len(d) and j>=0:
        k=value(a-b)
        if k==0:
            require(a-b,True);push(r,d[i][0]+d[j][0],a);i+=1;j-=1
            if i<len(d):a=d[i][1]
            if j>=0:b=d[j][1]
        elif k<0:
            require(b-a-one,False);push(r,d[i][0]+d[j][0],a);b=b-a;i+=1
            if i<len(d):a=d[i][1]
        else:
            require(a-b-one,False);push(r,d[i][0]+d[j][0],b);a=a-b;j-=1
            if j>=0:b=d[j][1]
    assert i==len(d) and j==-1
    return r,pal

def step(q):return transform(q,1,lambda a:a,lambda a,b:None)
def signature(q):return tuple((x,0 if n>=4 and x in (0,9,18) else n) for x,n in q)
def init(params,center):
    h=[]
    for u,v,y,z,flip in params:
        block=P+[9]*u+W+[18]*v+W[::-1]+[9]*y+[18-x for x in W]+[0]*z
        # Reversed or complemented inner units; exterior retained.
        if flip&1:block=block[::-1]
        if flip&2:block=[18-x for x in block]
        h+=block
    return encode(h+center+h[::-1])
def search(mixed):
    rng=random.Random(19602); examples={}; trans=pal=0; counts=Counter(); controls=0
    for idx in range(16 if mixed else 6):
        copies=rng.choice([2,3,4]); params=[(rng.randrange(4,30),rng.randrange(2,42),rng.randrange(4,30),rng.randrange(1,32),0 if not mixed or i==0 else rng.randrange(4)) for i in range(copies)]
        center=rng.choice([[],[0],[2],[8],[18],[9,0,9],[18,8,18]]) if mixed else [0]
        q=init(params,center);seen={}
        # independent literal integer verification for a subset
        n=None
        if idx<4:
            a=[x for x,k in q for _ in range(k)];L=len(a);s=[0]*L
            for i in range(L//2):s[i]=(a[i]+1)//2;s[L-1-i]=a[i]//2
            if L%2:s[L//2]=a[L//2]//2
            n=int(''.join(map(str,s)))
        for t in range(73 if mixed else 49):
            sig=signature(q); old=seen.get(sig)
            if old:
                ot,oq=old; delta=tuple(b-a for (_,a),(_,b) in zip(oq,q)); key=(sig,t-ot,delta)
                counts['repeat']+=1
                if min(delta)>=0 and max(delta)>0:counts['nondecreasing']+=1
                # diversify by actual drift, macro length and exterior parity, not duplicate long stock sizes
                coarse=(len(q),t-ot,tuple(sorted(Counter(delta).items())),sum(k for _,k in oq)%2)
                if coarse not in examples and t-ot<=36 and len(examples)<12:examples[coarse]=(oq,t-ot,idx,ot,delta)
            seen[sig]=(t,q)
            if t==(72 if mixed else 48):break
            q,p=step(q);trans+=1
            if n is not None:
                n+=int(str(n)[::-1]); ds=list(map(int,str(n)));assert q==encode([a+b for a,b in zip(ds,ds[::-1])]);assert p==(ds==ds[::-1]);controls+=1
            if p:pal+=1;break
    print('SCAN',trans,pal,controls,counts,'examples',len(examples),flush=True)
    return list(examples.values())

# Variables are the symmetric marked run lengths, all other runs fixed.
def chamber(oq,T):
    sig=signature(oq);indices=[i for i,(x,k) in enumerate(sig) if k==0 and i<=len(sig)-1-i];D=len(indices)
    if D==0:return None
    eye=np.eye(D+1,dtype=np.int64);one=eye[0];base=np.array([1]+[oq[i][1] for i in indices],dtype=np.int64)
    pos={i:j+1 for j,i in enumerate(indices)};pos.update({len(sig)-1-i:j+1 for j,i in enumerate(indices)})
    q=[(x,eye[pos[i]] if i in pos else k*one) for i,(x,k) in enumerate(oq)]
    value=lambda a:int(a@base); constraints={}
    def require(a,eq):
        assert value(a)==0 if eq else value(a)>=0
        if any(a[1:]):constraints[tuple(a)]=max(eq,constraints.get(tuple(a),False))
    for _ in range(T):
        q,p=transform(q,one,value,require);assert not p
    assert len(q)==len(oq) and all(x==y for (x,_),(y,_) in zip(q,oq))
    numeric=oq
    for _ in range(T):numeric,_=step(numeric)
    assert [(x,value(a)) for x,a in q]==numeric
    # Exact obstruction: output coordinate x_i - k for k>0 forces
    # a negative slope in any affine self-renewal along this chamber.
    forced=[]
    for i,(x,a) in enumerate(q):
        if i in pos and np.array_equal(a[1:],eye[pos[i],1:]) and a[0]<0:
            forced.append((i,int(a[0])))
    return D,len(constraints),forced

if __name__=='__main__':
    mixed=search(True);assert not mixed
    ex=search(False);maxd=maxc=0
    for i,(q,T,seed,t,delta) in enumerate(ex):
        d,c,forced=chamber(q,T)
        assert forced
        maxd=max(d,maxd);maxc=max(c,maxc)
        print('DIRECT',i,'clock',T,'witness',forced[0],'count',len(forced))
    print('FINAL',len(ex),maxd,maxc)
