def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)

def recognized(p,g,div11=True):
    ds=list(map(int,str(p))); L=len(ds); W=L-g
    if W<1 or ds!=ds[::-1]: return False
    S={(0,g,1 if g else 0,0)}
    for i in range(W//2):
        nxt=set()
        for u,v,h,r in S:
            for lo in range(10):
                for hi in range(1 if i==0 else 0,10):
                    q=lo+hi
                    a,s=divmod(q+u,10)
                    for b in (0,1):
                        vv,t=divmod(q+b,10)
                        if vv!=v or (s+h if g else s+t)!=ds[i]: continue
                        rr=(r+(-1)**i*lo+(-1)**(W-1-i)*hi)%11 if div11 else 0
                        nxt.add((a,b,t if g else 0,rr))
        S=nxt
        if not S: return False
    i=W//2
    for u,v,h,r in S:
        if W%2==0:
            if u==v and (not g or 2*h==ds[i]) and r==0: return True
        else:
            for d in range(1 if W==1 else 0,10):
                vv,s=divmod(2*d+u,10)
                if vv==v and (s+h if g else 2*s)==ds[i] and (not div11 or (r+(-1)**i*d)%11==0): return True
    return False

def forbidden():
    F={}; G={}
    for p in range(4):
        u,v=divmod(p,2)
        for q in range(19):
            for b in range(2):
                a,s=divmod(q+u,10); vv,t=divmod(q+b,10)
                if vv!=v: continue
                r=2*a+b
                F.setdefault((p,s+t),set()).add(r)
                for h in range(10): G.setdefault((10*p+h,s+h),set()).add(10*r+t)
    def scan(S,y,T): return set().union(*(T.get((p,y),()) for p in S))
    for d in range(1,10):
        A=set(range(4)); B=set(range(40))
        for y in [0,0,d,0,0]: A,B=scan(A,y,F),scan(B,y,G)
        assert not B and (not A if d%2 else A)
    print("9 exact all-port pattern checks")

def check(maxw=5):
    total=positives=0
    for W in range(1,maxw+1):
        actual={0:set(),1:set()}
        for n in range(10**(W-1),10**W):
            if n%11: continue
            m=step(n); p=step(m); g=len(str(m))-W
            if len(str(p))==len(str(m)) and str(p)==str(p)[::-1]: actual[g].add(p)
        for g in (0,1):
            L=W+g
            for half in range(10**((L-1)//2),10**((L+1)//2)):
                H=str(half); p=int(H+H[:L//2][::-1]); x=recognized(p,g)
                assert x==(p in actual[g]),(W,g,p,x,p in actual[g])
                total+=1; positives+=x
        print(W,{g:len(s) for g,s in actual.items()})
    print("target decisions",total,"accepted",positives)
    H="2001001002"
    for r in range(101):
        n=int(H+"0"*(len(H)+2*r)); h=H+"0"*r
        assert n%11==0 and str(step(n))==h+h[::-1]
    print("101 family audits")
if __name__=="__main__":
    forbidden();check()
