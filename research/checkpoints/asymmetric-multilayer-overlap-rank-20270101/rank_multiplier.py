"""Generalized rank multiplication, exact integer replay; no all-time assertion."""
from verify import ivalue, overlap_reflect
import sys
if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)

def family(m,k):
    assert m>=3 and k>=2
    Q=10**m; r=m+1; d=10**(m-1)+10
    A=Q+2; B=A+d; L=(k+1)*m
    I=[]
    def next_start(residue):
        if not I:
            assert residue==0
            return 0
        H=I[-1][0]+I[-1][1]
        g=2+(residue-(H//m+2))%k
        return H+g*m
    for j in range(k):
        p=next_start(j)
        I.extend([(p,L,Q),(p+L,L,Q+1)])
    for j in list(range(1,k))+[0]:
        p=next_start(j)
        I.append((p,L,B if j==0 else A))
    return I,r

def test():
    cases=0
    for m in range(3,13):
        for k in range(2,13):
            I,r=family(m,k); Q=10**m; S=(Q**k-1)//(Q-1)
            n=ivalue(I); H=I[-1][0]+I[-1][1]
            R,K=overlap_reflect(I,r); f=n+R
            assert len(str(n))==H+r and R==int(str(n)[::-1])
            assert K.count((Q-1)//9)==k and K.count(0)==2*k-1
            assert n%(Q-1)==0 and (n//(Q-1))%S==10**(m-1)+10
            assert f%(Q**k-1)==0 and n!=R and f!=int(str(f)[::-1])
            assert str(n)[m+1]==str(n)[-m-2]=='9'
            cases+=1
    print(f'PASS {cases} arbitrary-rank multiplication cases, m=3..12, k=2..12')
if __name__=='__main__': test()
