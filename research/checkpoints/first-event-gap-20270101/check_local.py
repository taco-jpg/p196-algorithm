"""Independent arithmetic checks for the paper proof; not orbit exploration.

Python 3 + sympy. The local enumeration is exhaustive for the binary ports
and allowed digit pairs. The unbounded block-family proof is in README.md;
the single displayed example merely checks its base arithmetic.
Actual observed output:
  Symbolic identity: exact; feasible local port/digit assignments checked: 4414
  Base block arithmetic: exact; c= [0, 0, 0, 1, 1, 0, 0] a= [2, -2, 3, 7, 2] b= [0, 0, -1, 0, 0, 0] u= [2, 8, 2, 7, 2]
  Illustration: 112651260040154011 -> 223102300102310222 -> 445115501105511544
"""
from itertools import product
import sympy as S

u,v,ci,cm,bi,bip,bmi,bmip,C,D=S.symbols("u v ci cm bi bip bmi bmip C D")
E=C+bi+bip-ci+cm
F=D+bmi+bmip-cm+ci
lhs=9*(ci-cm)+bi-bmip-10*bip+10*bmi
rhs=11*(bi+bmi)+10*(C-E)+D-F
assert S.expand(lhs-rhs)==0
n=0
for c,e,cn,en,d,f,dn,fn in product(range(2), repeat=8):
    for T in range(-2,3):
        lo=11*T+10*(cn-en)+dn-fn
        hi=11*T+10*(d-f)+c-e
        if abs(lo)>9 or abs(hi)>9: continue
        for x in range(10):
            p=x-lo
            if not 0<=p<=9: continue
            for y in range(10):
                q=y+hi
                if not 0<=q<=9: continue
                if not 0<=x+y+c-10*cn<=9: continue
                n+=1
                assert -1<=T<=1
                assert (T==-1)==(cn==d==1 and en==f==0)
                assert (T==1)==(cn==d==0 and en==f==1)
assert n==4414
print("Symbolic identity: exact; feasible local port/digit assignments checked:", n)
assert [241*11,140*11,23640*11,282*11,27282*11,465*11,45555*11]==[2651,1540,260040,3102,300102,5115,501105]
k=[0,4,6,3,2]; c=[0]; digits=[]
for i in range(6):
    v=(k[i] if i<5 else 0)+(k[i-1] if i>0 else 0)+c[-1]
    digits.append(v%10); c.append(v//10)
a=[k[i]+k[4-i]-9*c[5-i] for i in range(5)]; b=[0]; q=[]
for x in a:
    z=x+b[-1]; q.append(z%10); b.append(z//10)
assert c==[0,0,0,1,1,0,0] and a==[2,-2,3,7,2] and b==[0,0,-1,0,0,0] and q==[2,8,2,7,2]
print("Base block arithmetic: exact; c=",c,"a=",a,"b=",b,"u=",q)
r,s=4,2; W=2*r+6; L=W+2*s; Q=10**(L-2)+1
N=2651*10**(W-4)+260040*10**r+1540
N1=3102*10**(W-4)+300102*10**r+3102
N2=5115*10**(W-4)+501105*10**r+5115
X=11*Q+10**s*N; X1=22*Q+10**s*N1; X2=44*Q+10**s*N2
rev=lambda n:int(str(n)[::-1])
assert X+rev(X)==X1 and X1+rev(X1)==X2 and X2==rev(X2)
print("Illustration:",X,"->",X1,"->",X2)
