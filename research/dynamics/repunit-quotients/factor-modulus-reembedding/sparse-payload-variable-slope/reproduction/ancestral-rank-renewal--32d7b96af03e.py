"""Paper-level parametric G-containing rank jump, not an all-time proof."""
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def val(q): return sum(x*10**i for i,x in enumerate(q))
def raw(n):
    d=list(map(int,str(n)[::-1])); return [a+b for a,b in zip(d,d[::-1])]
def fold(q,m): return [sum(q[j::m]) for j in range(m)]
def digits(n): return list(map(int,str(n)[::-1]))
def source(q):
    assert q==q[::-1] and len(q)%2==0 and 1<=q[0]<=9
    d=[0]*len(q)
    for i in range(len(q)//2):
        d[i]=max(0,q[i]-9); d[-1-i]=q[i]-d[i]
    n=val(d); assert raw(n)==q
    return n

def construct(r):
    assert r>=3 and r%2==1
    e=2*r; f=2*e; D=10**f-1; E=10**e-1
    L=[5,0]+[10,10,0,0]*((r-1)//2)
    C=L+[3]+[10,10,2,13,0,0,13,2]*((r-1)//2)+[10,10,3]+L[::-1]
    B=[10]+[1]*(e-2)+[0,7,1,1]+[6,6,1,1]*(r-1)+[7,0]+[1]*(e-2)+[10]
    A=[1]+[2]*(e-2)+[1,7,8,2]+[7,12,7,2]*(r-1)+[8,7,1]+[2]*(e-2)+[1]
    Q=[2]+[4]*(e-2)+[2,14,16]+[4,15]*(2*r-2)+[4,16,14,2]+[4]*(e-2)+[2]
    assert len(C)==len(B)==2*f and len(A)==len(Q)==2*f+1
    Y=source(C); X=val(C); S=val(B); N=val(A); M=val(Q)
    T=step(M); U=step(T); V=step(U)
    path=[Y,X,S,N,M,T,U,V]
    assert [raw(n) for n in path[:4]]==[C,B,A,Q]
    assert all(step(x)==y for x,y in zip(path,path[1:]))
    assert all(x!=rev(x) for x in path)
    assert [len(str(x)) for x in path]==[2*f]*2+[2*f+1]*5+[2*f+2]
    R=[4]*(e-1)+[1,8]+[5]*(e-1); R+=R[::-1]
    assert T==11*val(R) and fold(R,f)==[9]*f
    assert fold(A,f)==[4,9,14,9]*r
    assert fold(A,e)==[18]*e
    assert N%D==495*(D//9999) and N%E==0
    expect=[9]*f; expect[e-1]=8; expect[e+1]=10
    assert fold(digits(M),f)==expect and M%D==99*10**(e-1) and M%E!=0
    assert T%D==U%D==0
    assert fold(digits(U),f)==[19,8]+[9]*(f-2)
    assert V%D==(10-10**(f-1))%D
    assert V%E==(10-10**(e-1))%E
    return path

if __name__=='__main__':
    import sys
    sys.set_int_max_str_digits(0)
    for r in range(3,402,2): construct(r)
    print('200 parametric exact paths passed (odd r=3..401)')
    print('r=3:', *construct(3),sep='\n')
