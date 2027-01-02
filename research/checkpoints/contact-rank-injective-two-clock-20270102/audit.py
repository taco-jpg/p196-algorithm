import sys
sys.set_int_max_str_digits(0)
def step(n): return n+int(str(n)[::-1])
def stock(n):
    a=str(n); l=(len(a)-1)//2; r=len(a)//2
    while l>=0 and a[l]==a[r]=='9': l-=1; r+=1
    return r-l-1

def contacts(limit):
    out=[]
    for s in range(1,limit+1):
        n=int('904'+'9'*s+'508'); t=0
        while stock(n)>0:
            n=step(n);t+=1
        out.append((s,t,n))
    return out

# Exhaust the paired-contact center identity for all two-digit caps.
controls=0
for H in range(10,100):
    for T in range(100):
        a=int(f'{H}8{T:02d}');b=int(f'{H}98{T:02d}')
        A,B=step(a),step(b)
        assert len(str(B))==len(str(A))+1
        assert A<B and step(A)<step(B)
        assert step(step(A))!=step(step(B))
        controls+=1
# Independent literal contact controls; not the unbounded proof.
cs=contacts(180)
for i,(s,t,n) in enumerate(cs):
    assert n%9==8*pow(2,t,9)%9
    if i:
        S,T,N=cs[i-1]
        assert t>=T and len(str(n))>len(str(N))
        assert t-T<=5
for k in range(4):
    vals=[]
    for s,t,n in cs:
        for _ in range(k):n=step(n)
        vals.append(n)
    assert len(vals)==len(set(vals))
print('paired center controls',controls,'literal contacts',len(cs),'collision-free offsets',4)
