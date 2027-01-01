"""Independent literal checks, not an all-time proof."""
from itertools import product
import random
import sys
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

def value(ds):
    return int(''.join(map(str, ds[::-1])))

def rev(n):
    return int(str(n)[::-1])

def carries(ds):
    out = []
    c = prev = 0
    for d in [*ds, 0]:
        c = (prev + d + c) // 10
        out.append(c)
        prev = d
    return out

def ordinary_first(ds):
    assert ds == ds[::-1] and 1 <= ds[0] <= 8
    e = carries(ds)
    assert e == e[::-1] and e[-1] == 0
    h = [int(d >= 5) for d in ds]
    q = [2*d - 10*h[i] + (h[i-1] if i else 0) + e[i+1] - e[i]
         for i, d in enumerate(ds)]
    if h[-1]:
        q.append(h[-1])
    assert all(0 <= a <= 9 for a in q)
    return q

def high_odd_transfer(ds):
    assert ds == ds[::-1] and ds[:3] == [9, 7, 9]
    assert all(d in (5, 7, 9) for d in ds)
    L = len(ds)
    q = [0] + [ds[i-1]+ds[i]-9 for i in range(1,L)] + [9]
    a = [1, q[1]-1] + [q[i-1]+q[i] - 9*int(q[i-1]+q[i]>=10)
                           for i in range(2,L)] + [q[1]-1, 1]
    assert a == a[::-1] and a[:3] == [1,6,5]
    return q, a

def transfer(y):
    m = len(y)-1
    assert m >= 4 and y == y[::-1] and y[:2] == [1,1]
    assert all(v in (0,1) for v in y)
    d = [5+4*y[i//2] if i%2 == 0 else 7 for i in range(2*m+1)]
    q, a = high_odd_transfer(d)
    edge = lambda u,v: 5 if u==v==1 else 6 if u==v==0 else 1
    expected = [1,6]
    for j in range(1,m+1):
        expected.append(edge(y[j-1],y[j]))
        if j < m: expected.append(5 if y[j] else 6)
    expected += [6,1]
    assert a == expected
    u = ordinary_first(a)
    assert max(u) <= 4 and not any(carries(u))
    b = [x+z for x,z in zip(u,u[::-1])]
    bb = [5,5]
    for j in range(1,m+1):
        bb.append(2 if y[j-1]==y[j]==1 else 6)
        if j < m:
            l = int(y[j-1]!=y[j]); r = int(y[j+1]!=y[j])
            bb.append((2 if y[j] else 6)-l-r)
    bb += [5,5]
    assert b==bb and b==b[::-1]
    v = ordinary_first(b)
    M = len(b)
    w = carries(v)
    isolated = {2*j+1 for j in range(1,m) if y[j-1]==1 and y[j]==0 and y[j+1]==1}
    expect_w = [int(i in isolated or i-1 in isolated) for i in range(M+1)] + [0]
    assert w == expect_w and w[:-1]==w[-2::-1]
    c = [v[i]+v[M-i]-9*w[i] for i in range(M+1)]
    assert all(0 <= a <= 9 for a in c) and c==c[::-1]
    assert c[:3] == [2,0,6] and c[3] in (6,8)
    return d,q,a,u,b,v,c

def literal(rows, calendar):
    n = 11*value(rows[0]); cal=''
    for t, ds in enumerate(rows):
        assert n == 11*value(ds), (t,n,ds)
        assert n != rev(n), (t,n)
        if t+1<len(rows):
            nn=n+rev(n)
            cal += 'G' if len(str(nn))>len(str(n)) else 'F'
            n=nn
    assert cal==calendar, cal

def main():
    count=0
    for free in range(8):
        for h in product((0,1),repeat=free):
            for middle in ([],[0],[1]):
                half=[1,1,*h]
                y=half+middle+half[::-1]
                if len(y)<5:continue
                literal(transfer(y),'GFFFGF');count+=1
    rng=random.Random(196)
    for free in (8,32,128,512):
        for _ in range(25):
            h=[1,1]+[rng.randrange(2) for _ in range(free)]
            y=h+[rng.randrange(2)]+h[::-1]
            literal(transfer(y),'GFFFGF');count+=1
    odd_count=0
    for free in range(6):
        for h in product((5,7,9),repeat=free):
            for center in ([],[5],[7],[9]):
                half=[9,7,9,*h];d=half+center+half[::-1]
                q,a=high_odd_transfer(d)
                literal((d,q,a),'GF');odd_count+=1
    print(f'PASS: {count} arbitrary alternating-pal packet checks; {odd_count} general ternary high-odd checks')
    for h in ([1,1,0,0,1,1],[1,1,0,1,0,1,1]):
        rows=transfer(h);n=11*value(rows[-1]);print('sample K0,K6:',value(rows[0]),n//11)
        cal='';ret=[]
        for t in range(1,5):
            nn=n+rev(n);cal+='G' if len(str(nn))>len(str(n)) else 'F';n=nn
            if n==rev(n):break
            if n//11==rev(n//11):ret.append(6+t)
        print('next four clocks (diagnostic only):',cal,'pal quotient returns',ret)
if __name__=='__main__':main()
