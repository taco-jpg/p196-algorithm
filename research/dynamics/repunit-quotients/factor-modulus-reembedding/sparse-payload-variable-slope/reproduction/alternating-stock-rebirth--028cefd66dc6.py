"""Exact decimal regression of variable-rank stock rebirth; not an all-time proof."""
import sys
sys.set_int_max_str_digits(0)

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def digits(n): return list(map(int,str(n)[::-1]))
def stock(n):
    a=digits(n); i=(len(a)-1)//2; j=len(a)//2
    while i>=0 and a[i]==a[j]==0: i-=1; j+=1
    return j-i-1 if j-i>1 else 0
# for odd width with nonzero center, j=i so result0; for even initial j=i+1 ->0

def family(e):
    assert e>=5 and e%4==1
    w=5*e;k=(w-5)//4
    q=[0]*w
    for j in range(e):
        if j in (0,e-1):
            q[j if j==0 else j+4*e]=18
            for i in range(j,w,e):
                if i%2:q[i]=9
        elif j%2==0:
            for i in range(j,w,e):
                if i%2:q[i]=18
        else:
            for h in (0,2,4): q[j+h*e]=18 if h==2 else 9
    assert q==q[::-1] and q[:2]==[18,9] and q[w//2]==0
    assert all(q[i] in (9,18) if i%2 else q[i]==0 for i in range(2,w-2))
    assert all(sum(q[j::e])==36 for j in range(e))
    d=[None]*w
    for j in range(e):
        jj=e-1-j
        if j>jj:continue
        if j==jj:
            for i in range(j,w,e):
                h=w-1-i
                if i>h:continue
                if i==h:d[i]=q[i]//2
                else:d[i]=max(0,q[i]-9);d[h]=q[i]-d[i]
        else:
            lo=sum(max(0,x-9) for x in q[j::e]); slack=18-lo
            for i in range(j,w,e):
                low=max(0,q[i]-9); high=min(9,q[i])
                take=0 if i==1 else min(slack,high-low)
                d[i]=low+take;d[w-1-i]=q[i]-d[i];slack-=take
            assert slack==0
    assert all(x is not None for x in d) and d[-1]==9 and d[1]==0 and d[-2]==9
    assert all(sum(d[j::e])==18 for j in range(e))
    n=sum(x*10**i for i,x in enumerate(d));a=step(n);b=step(a);c=step(b)
    s=5*e-5
    assert [stock(x) for x in (n,a,b,c)]==[1,0,s,s-1]
    assert b==991*10**(s+3)+89 and c==1971*10**(s+3)+288
    assert [len(str(x)) for x in (n,a,b,c)]==[w,w+1,w+1,w+2]
    assert all(x!=rev(x) for x in (n,a,b,c))
    Q=10**e-1
    assert n%Q==0 and a%Q==0 and b%Q!=0
    return n,a,b,c

if __name__=='__main__':
    for e in range(5,802,4):family(e)
    print('200 parametric rank/stock bridges checked; max rank 801')
    print('rank5 example:',family(5))
