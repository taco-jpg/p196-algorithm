"""Exact affine-run certificate for every m>=10 (not a sampled rank grid)."""
MIN=10
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def ge(x):return x[0]>=0 and x[0]*MIN+x[1]>=0
Z=(0,0);ONE=(0,1)
def push(s,d,k):
    assert ge(k),(d,k)
    if k==Z:return
    assert ge(sub(k,ONE)),(d,k)
    if s and s[-1][0]==d:s[-1]=(d,add(s[-1][1],k))
    else:s.append((d,k))
def word(*parts):
    s=[]
    for p in parts:
        if isinstance(p,str):
            for d in p:push(s,int(d),ONE)
        else:push(s,*p)
    return s
def combine(s,carry_mode):
    x=s[::-1];y=s;i=j=0;u=x[0][1];v=y[0][1];c=0;out=[]
    while i<len(x) and j<len(y):
        if ge(sub(u,v)):k=v
        else:
            assert ge(sub(v,u));k=u
        q=x[i][0]+y[j][0]
        if carry_mode:
            w=q+c;push(out,w%10,ONE);c=w//10
            w=q+c
            assert w//10==c
            push(out,w%10,sub(k,ONE))
        else:push(out,q,k)
        u=sub(u,k);v=sub(v,k)
        if u==Z:
            i+=1
            if i<len(x):u=x[i][1]
        if v==Z:
            j+=1
            if j<len(y):v=y[j][1]
    assert i==len(x) and j==len(y)
    if carry_mode:
        if c:push(out,c,ONE)
        ans=out[::-1];assert ans[0][0]!=0
        return ans
    return out
def step(s):return combine(s,True)
def pair_sums(s):return combine(s,False)
def nonpal(s):
    return any(d!=e or ge(sub(sub(k,l),ONE)) or ge(sub(sub(l,k),ONE))
               for (d,k),(e,l) in zip(s,s[::-1]))
def pretty(s):return ' '.join(str(d)+'^'+str(k) if k!=ONE else str(d) for d,k in s)
S=word('33000400',(0,(1,-6)),'767799',(9,(1,-6)),'059490')
E=word('97174440',(0,(1,-5)),'767799',(9,(1,-6)),'3448268')
rows=[S]
for t in range(1,13):
    rows.append(step(rows[-1]))
    print(t,pretty(rows[-1]))
assert rows[9]==E
assert all(nonpal(s) for s in rows)
qs=[3,12,4,9,5,4,9,9];qe=[17,13,3,15,8,8,7,9]
def splits(q,a):return [q0-int(d) for q0,d in zip(q,a)]
def low(q,a):
    digits=splits(q,a)+q[len(a):]
    assert all(0<=x<=9 for x in digits)
    return sum(d*10**i for i,d in enumerate(digits))
vs=low(qs,'2949');ve=low(qe,'9939')
assert vs-10**8==-549969 and ve-10**8==-2113952
B=set()
for x in range(5,10):
    for y in range(4,10):
        w=f'{14-x}{13-y}{y}{x}'
        B.add(int(w)+1)
        u=word('2949',(0,(1,-2)),w,(9,(1,-6)),f'{vs:08d}')
        v=word('9939',(0,(1,-1)),w,(9,(1,-5)),f'{ve:08d}')
        assert pair_sums(u)==pair_sums(S) and pair_sums(v)==pair_sums(E)
        assert step(u)==rows[1] and step(v)==rows[10]
        assert nonpal(u) and nonpal(v)
assert len(B)==30 and 5500 in B
q11=[17,4,16,9,9,14,12,15];a11='949'
lo11=splits(q11,a11)+[q-9 for q in q11[3:]]
C11=sum(x*10**i for i,x in enumerate(lo11))
assert C11==63500708
J=word(a11,(9,(1,1)),'989',(0,(1,-4)),f'{C11:08d}')
assert pair_sums(J)==pair_sums(rows[11]) and step(J)==rows[12] and nonpal(J)
print('q11:',pretty(pair_sums(rows[11])))
print('q12:',pretty(pair_sums(rows[12])))
print('PASS: all m>=10, 30 rank-jump aliases, clocks 0..12 and odd-width sign-switch.')
