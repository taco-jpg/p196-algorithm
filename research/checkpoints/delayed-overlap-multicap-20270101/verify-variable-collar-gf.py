"""Exact finite full-port pump certificate; literal arithmetic is supplementary."""
from itertools import product

def rev(n): return int(str(n)[::-1])
def F(n): return n + rev(n)
def raw(n):
    s=str(n)
    return [int(s[i])+int(s[-1-i]) for i in range(len(s)//2)]
def num(s): return int(s or '0')
def E(A,q,y,B):
    l,h,d=A; L,H,D=B
    assert L==(q+l)//10 and h==(q+H)//10
    assert y==d+(q+l)%10 and D==(q+H)%10

def pair(A,q,Q,y,Y,B):
    E(A[0],q,y,B[0]); E(B[1],Q,Y,A[1])
def head_center(A,head,center,outer,last):
    E((0,1,1),head,outer,A[0]);l,h,d=A[1]
    assert h==(center+l)//10 and last==d+(center+l)%10

def certificate(sign):
    plus=sign==1
    S0=((1,0,1),(0,0,0) if plus else (1,1,9))
    S1=((1,1,2),S0[1]);S2=((1,1,0),(0,0,2) if plus else (1,1,7))
    S3=((1,0,9),(0,0,1) if plus else (1,1,8))
    A=((0,0,0),(0,0,9) if plus else (1,1,0))
    B=((0,0,9),(0,0,0) if plus else (1,1,9))
    for H in S0,S1: head_center(H,11,2 if plus else 16,2,2 if plus else 16)
    def coll(X,j,y,Y): pair(X,9+j,j if plus else 18-j,y,y if plus else 18-y,Y)
    coll(S1,0,2,S2);coll(S2,2,2,S1);coll(S2,2,2,S0);coll(S0,0,1,S3)
    pair(S3,0,1 if plus else 17,10,10 if plus else 8,A)
    pair(A,9,9,9,9,B);pair(B,0,0 if plus else 18,9,9,A)
    if plus: E(B[0],0,9,B[1])
    else:
        T=((0,1,1),(0,1,1));pair(B,0,18,9,9,T);assert T[0]==T[1]

# Both arbitrary-length loops return the complete paired port, not merely a digit.
for sign in (1,-1):certificate(sign)

# Independent complementary cross-sign 22-pair pump.
bs=[4,6,2,8,0,9,18,1,7,3,5,5,3,7,1,18,9,0,8,2,6,4]
ports=[((0,0,4),(0,0,4)),((0,0,4),(0,0,6)),((0,0,6),(0,0,2)),((0,0,2),(0,0,8)),((0,0,8),(0,0,0)),((0,1,1),(1,0,9)),((0,1,0),(1,0,8)),((1,0,8),(0,1,2)),((0,0,1),(0,0,7)),((0,0,7),(0,0,3)),((0,0,3),(0,0,5)),((0,0,5),(0,0,5)),((0,0,5),(0,0,3)),((0,0,3),(0,0,7)),((0,0,7),(0,0,1)),((0,1,2),(1,0,8)),((1,0,8),(0,1,0)),((1,0,9),(0,1,1)),((0,0,0),(0,0,8)),((0,0,8),(0,0,2)),((0,0,2),(0,0,6)),((0,0,6),(0,0,4)),((0,0,4),(0,0,4))]
assert ports[0]==ports[-1]
H=((1,0,4),(0,0,5));head_center(H,14,8,5,13);pair(H,4,5,9,9,ports[0])
for i,b in enumerate(bs):
    y=8+2*(i%2);pair(ports[i],b,b,y,18-y,ports[i+1])
assert ports[11][0]==ports[11][1]

def comp(P):l,h,d=P;return (1-l,1-h,9-d)
def cp(P):return (P[0],comp(P[1]))
head_center(cp(H),14,10,5,5);pair(cp(H),4,13,9,9,cp(ports[0]))
for i,b in enumerate(bs):
    y=8+2*(i%2);pair(cp(ports[i]),b,18-b,y,y,cp(ports[i+1]))
E(cp(ports[5])[0],9,10,cp(ports[5])[1])

def check_three(n,r,s,C,word):
    R=10**r;y=F(n);z=F(y)
    assert len(str(n))==2*r-1 and len(str(y))==len(str(z))==2*r
    assert raw(y)==word and z==(R+s)*C
    assert y%(R-1) and y%(R+1)
    assert all(x!=rev(x) for x in (n,y,z))
    return y,z

# Variable collar/body: source J has width p-t, with harmless padded zeros.
rows=0
for j,h in product(range(9),repeat=2):
    t=2*j+2
    for s in (1,-1):
        p=4*j+8+4*h+(s==-1);Q=10**p;r=p+1
        if s==1:
            J=num('02'*j+'0'*(2*h+4)+'90'*(h+1));e=10**t*(J+1)-1
            n=(Q+1)*(2*Q+e)
            C=num('2'*(2*j+2)+'1'+'0'*(4*h+4)+'1'+'2'*(2*j+1))
            w=[2]+[2]*(2*j)+[1,10]+[9]*(4*h+3)+[10,1]+[2]*(2*j)+[2]
        else:
            J=num('02'*j+'0'*(2*h+4)+'9'+'09'*(h+1));e=10**t*J
            n=(Q-1)*(2*Q+e+1)
            C=num('2'*(2*j+2)+'0'+'9'*(4*h+5)+'8'+'7'*(2*j)+'8')
            w=[2]+[2]*(2*j)+[1,10]+[9]*(4*h+4)+[8,17]+[16]*(2*j)+[16]
        y,z=check_three(n,r,s,C,w);rows+=2
print('PASS independent collar/body pump edges;',rows,'literal clocks')
rows=0
for k in range(13):
    for plus in (True,False):
        b=[4]+bs*k+bs[:11 if plus else 5];m=2*len(b)+(not plus);p=m+1;r=p+1;Q=10**p
        L=[];R=[]
        for i,v in enumerate(b):
            if plus: a=max(0,v-(8 if i==0 else 9));c=v-a
            else: c=max(1 if i==0 else 0,9-v);a=c+v-9
            L.append(str(a));R.append(str(c))
        J=num(''.join(L+([] if plus else ['0'])+R[::-1]))
        if plus:
            n=(Q+1)*(5*Q+10*J+9);w=[5,9]+[8,10]*((r-4)//2)+[9,13];C=(65900*10**(r-4)+155)//11;s=-1
        else:
            n=(Q-1)*(5*Q+10*J+1);w=[5,9]+[8,10]*((r-5)//2)+[8,9,5];C=(659000*10**(r-5)-155)//11;s=1
            # U=[5,9,(8,10)^h,8,9,5]: 59000*T + 90000*(T-1)/99 + 895.
            C=(659000*10**(r-5)-155)//11
        check_three(n,r,s,C,w);rows+=2
print('PASS reciprocal GF sign-switch full-state pump;',rows,'literal clocks')

# Delayed slack: the intermediate already carries the LARGER factor. Not a GF renewal.
count=0;clocks=0
for L,M in [(1,1),(1,3),(2,2),(3,3),(4,5),(7,3),(10,4),(17,11),(25,4)]:
    p=2*L+1+M;Q=10**p;r=p+1+L;R=10**r;c=p+1-L;J=num('1'*M)
    n=(Q-1)*(Q+10**(L+1)*J+1);y=F(n);z=F(y)
    assert raw(y)==[1,0]+[9]*(L+M-2)+[18,17]+[18]*L
    assert y==(R-1)*11*10**(c-2) and z==(R-1)*(11*10**(c-2)+99)
    assert all(x!=rev(x) for x in (n,y,z));D=z//(R-1)-1;delay=0
    while D<R:
        assert D%9==1 and not (R-1)*(D+1)==rev((R-1)*(D+1))
        D=10**len(str(D))+D-rev(D);delay+=1
    assert delay>=2*L+1;count+=1;clocks+=delay
print('PASS slack alias diagnostic;',count,'seeds;',clocks,'safe precontact clocks; no all-time claim')
