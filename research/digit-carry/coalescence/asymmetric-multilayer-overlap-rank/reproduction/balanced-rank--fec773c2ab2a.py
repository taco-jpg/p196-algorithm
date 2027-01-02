"""Exact physical replay of compensated rank doubling and a same-next alias.
The paper argument quantifies over all m>=3,h>=0; this replay is diagnostic.
"""
import sys
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

Z = (0, 0)
P = [(0,0),(9,9),(9,9),(8,9),(9,9),(9,9),(0,0),(1,0)]
A = [(8,8),(8,9),(9,9),(1,1),(1,0)]
B = [(8,0),(8,9),(9,9),(1,9)]
Q0 = [(1,9),(10,18),(18,18),(16,9),(17,9),(9,9),(0,0),(2,1),
      (1,9),(9,9),(8,8),(8,0),(9,9),(9,9),(8,9),(9,9),(10,9),
      (0,9),(10,9),(9,9),(8,9),(9,9),(9,0),(8,8),(8,9),(9,9),
      (1,1),(2,0),(0,9),(9,9),(17,9),(16,18),(18,18),(10,9)]
Q1 = [(3,9),(1,18),(18,18),(14,0),(15,9),(9,9),(1,0),(4,2),
      (2,18),(18,18),(16,16),(16,0),(18,18),(18,18),(17,9),(9,9),
      (0,9),(2,9),(0,9),(9,9),(17,18),(18,18),(18,0),(16,16),
      (16,18),(18,18),(2,2),(4,0),(1,9),(9,9),(15,0),(14,18),
      (18,18),(1,9)]

def pad(T,h):
    return T[:12]+[Z]*(2*h)+T[12:23]+[Z]*(2*h)+T[23:]

def numeral(D,m):
    s = ''.join(str(a)+str(b)*(m-1) for a,b in D[:-1])+str(D[-1][0])
    return int(s[::-1])

def qblocks(D):
    J=len(D)-1
    return [(D[j][0]+D[J-j][0],D[j][1]+D[J-1-j][1]) for j in range(J)],D[0][0]+D[J][0]

def carry_blocks(T,top):
    c=0; C=[]; O=[]; counts=[[0,0],[0,0]]
    for j,(a,b) in enumerate(T):
        f=(a+c)//10; g=(b+f)//10
        assert (b+g)//10==g
        C.append((f,g)); counts[j%2][0]+=f; counts[j%2][1]+=g
        if f==g: O.append((a+c-10*f,b-9*f))
        else: O.append(None)
        c=g
    assert (top+c)//10==0
    return C,O,(top+c,0),counts

def step(n): return n+int(str(n)[::-1])

def literal(n):
    s=str(n)[::-1]; c=0; out=[]; K=0
    for x,y in zip(s,s[::-1]):
        v=int(x)+int(y)+c; out.append(v%10); c=v//10
        K=10*K+c
    if c: out.append(c)
    return int(''.join(map(str,out))[::-1]),K//10,c

def test_one(m,h):
    assert m>=3 and h>=0
    Q=10**m; U=(Q-10)//9; a=Q+2+U; b=Q+2+9*U; delta=b-a
    M=Q*Q-1; J=34+4*h; H=J-1
    ps=[0,3,11+2*h,14+2*h,23+4*h,30+4*h]
    N=sum(v*(Q**3-1)*Q**p for v,p in zip([Q,Q+1,Q,Q+1,a,b],ps))
    D=P+[Z]*(3+2*h)+P+[Z]*(4+2*h)+A+[Z]*2+B+[(1,0)]
    assert len(D)==J+1 and numeral(D,m)==N
    T,t=qblocks(D); assert T==pad(Q0,h) and t==1
    C,O,ot,counts=carry_blocks(T,t)
    assert counts==[[6,6],[6,6]] and ot==(2,0) and all(x is not None for x in O)
    X,K,c=literal(N); assert c==0 and X==step(N)==numeral(O+[ot],m)
    assert K%M==6*(M//9)
    T,t=qblocks(O+[ot]); assert T==pad(Q1,h) and t==3
    C,_,ot,counts=carry_blocks(T,t)
    assert counts==[[10,9],[10,9]] and ot==(3,0)
    Y,K2,c=literal(X); assert c==0 and Y==step(X)
    assert K2%M==((Q+1)*(Q//10))%M
    V=step(Y)
    assert Y+99*K==2*X and V+99*K2==2*Y
    assert N%(Q-1)==0 and N%M==(Q-1)*delta
    assert X%M==Y%M==0
    assert V%M==(Q+1)*(Q//10-10) and V%(Q-1)==2*(Q//10-10)
    alias=N-delta*(Q**H-1)
    assert alias>0 and alias!=N and alias%M==0 and step(alias)==X
    for z in (N,X,Y,V,alias): assert str(z)!=str(z)[::-1] and len(str(z))==J*m+1
    # Two mirrored interior nines remain at N,X,Y, proving all three outgoing safety checks.
    i=2*m+1
    for z in (N,X,Y):
        s=str(z)[::-1]; assert s[i]==s[-1-i]=='9'
    return N,alias,X,Y,V

if __name__=='__main__':
    cases=0
    for m in (3,4,5,8,13,30,80):
        for h in (0,1,2,4,12,40):
            test_one(m,h); cases+=1
    print(f'PASS {cases} exact balanced-rank + alias instances; arbitrary-parameter proof is separate')
    print('m=3,h=0:')
    for label,z in zip(('N','alias','F(N)','F^2(N)','F^3(N)'),test_one(3,0)):
        print(label,z)
