"""All-length LOCAL certificate; see variable-return.md for coverage proof."""
from itertools import product
P={(0,0,0):[6,6],(0,0,1):[4,3],(0,1,0):[4,4],(0,1,1):[6,6],(1,0,0):[3,4],(1,0,1):[1,1],(1,1,0):[6,6],(1,1,1):[8,8]}
def pack(y):
    return [2,0,6]+sum([P[tuple(y[j-1:j+2])] for j in range(1,len(y)-1)],[])+[6,0,2]
def get(a,i):
    return a[i] if 0<=i<len(a) else 0

def mult_local(a):
    n=len(a);s=[get(a,i)+get(a,i-1) for i in range(n+1)]
    e=[int(x>=10 or x==9 and get(s,i-1)>=10) for i,x in enumerate(s)]
    for i,x in enumerate(s):
        assert e[i]==(x+get(e,i-1))//10,('mult',a,i,s,e)
    return e

def norm_local(raw,clock):
    if clock in (0,1):cs=[int(x>=10) for x in raw]
    elif clock==2:cs=[int(x>=9) for x in raw]
    else:cs=[int(x>=10 or x==9 and get(raw,i-1)>=10) for i,x in enumerate(raw)]
    d=[x+get(cs,i-1)-10*cs[i] for i,x in enumerate(raw)]
    for i,x in enumerate(raw):
        assert 0<=d[i]<=9,('norm',clock,i,raw,cs,d)
    return d,cs

def local_update(A,B,clock):
    n=len(A);assert len(B)==n
    e=mult_local(A);f=mult_local(B[::-1])[::-1]
    assert not e[-1] and not f[0], ('delta',clock,A,B)
    ra=[A[i]+B[i]+f[i+1]-f[i] for i in range(n)]
    rb=[A[i]+B[i]+e[i]-e[i+1] for i in range(n)]
    a,ca=norm_local(ra,clock);br,cb=norm_local(rb[::-1],clock);b=br[::-1]
    g=int(clock==2)
    assert ca[-1]==cb[-1]==g,('growth',clock,A,B,a,b,ca,cb)
    if g:a+=[g];b=[g]+b
    assert a[-1]>0 and b[0]>0,('leading',clock,A,B)
    return a,b

def nonpal_guard(A,B):
    e=mult_local(A); f=mult_local(B[::-1])[::-1]
    assert not e[-1] and not f[0]
    nlo=[get(A,i)+get(A,i-1)+get(e,i-1)-10*e[i] for i in range(4)]
    nhi=[get(B,i-1)+get(B,i)+get(f,i+1)-10*f[i] for i in range(4)]
    assert nlo!=nhi,(A,B,nlo,nhi)

def check(y):
    A=B=pack(y)
    nonpal_guard(A,B)
    for clock in range(4):
        A,B=local_update(A,B,clock)
        nonpal_guard(A,B)
    assert A==B, ('return',y,A,B)
    assert A[:2]==[7,9] and A[-2:]==[9,7], ('cap',y,A,B)
    assert not mult_local(A)[-1]
    return A

if __name__=='__main__':
    count=0
    for n in range(1,15):
        for mid in product((0,1),repeat=n):
            check([1,1,*mid,1,1]);count+=1
    assert count==32766
    print('PASS: all 32766 local-neighborhood representatives; all local assertions')
