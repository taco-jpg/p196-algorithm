"""
P196 reciprocal sign/scale roles with nonuniform borrow-tape payload.
Independent lane; 2027-01-01. Prior identity: 264efb9219a41235b7d1a34ec9f1590e1ac7a956.
STATUS: exact parametric two-clock bridge and dual rank aliases; NOT all-time
closure; no decimal Lychrel existence theorem, no Lean certification.

Definitions: F(n)=n+rev(n), ordinary decimal reversal. R_d is reversal padded
to exactly d digits. A same-folded representative has equal digit sums at
every mirror pair and equal true width; hence F is identical, but a
representative is NOT an extra physical step.

THEOREM 1 (independent nonuniform tape).
Let d>=4 be even, L=10^d, m>=d, Q=10^m. Let B have d digits, first 2,
last 5, and unequal digits in every mirror pair. R=rev(B), a=L-R,
D=R-B-1. Define N=(Q-1)((a+1)Q-B), M=(Q+1)((R+1)Q-(B+1)).
There is a binary anti-palindromic tape U of length d-2 (padded with
leading zeros) such that
  J=99U+11,
  F(N)=F(M)=Y=(L+1)Q^2-JQ+L/10-1.
Conversely every such tape is realized by choices of the interior digits
of B from {3,4}. Thus the middle coefficient is genuinely adjustable
and takes 2^((d-2)/2) distinct values. No scalar 11Q cap is assumed.

Proof. Write B digits b_i low-to-high, e_i=b_(d-1-i)-b_i. In D
normalization use debt c_0=1; c_(i+1)=1 iff e_i<0, since e_i!=0.
Then D's digit at i is e_i-c_i+10c_(i+1); c_d=0, c_1=1.
Anti-reflection gives c_i+c_(d+1-i)=1 for 1<=i<=d.
Extend c_(d+1)=0. The mirror digit sum is 9-c_i+c_(i+2).
Set U=sum_{i=2}^{d-1} c_i 10^(i-2), so U is binary anti-palindromic.
Summation gives D+R_d(D)=L-1-99U-11. All borrows are binary
and final debt is zero. Every tape is realized by choosing 4 at low
member of an interior pair when c_(i+1)=1, otherwise 3; the reflected
digit is 3 or 4 respectively.

N's padded base-Q blocks (top to bottom) are a | Q-L+D | B;
M's are R+1 | D | Q-B-1. Both have true width 2m+d. Direct padded
reversal gives
  rev(N)=R Q^2+(R_d(D)+1)Q-L+R_d(a),
  rev(M)=a Q^2+(R_d(D)-L)Q+B+L/10.
Here R_d(a)=L-1-B+L/10 because R ends 2; R+1 ends 3.
Substitution proves the two exact next identities. The leading/trailing
digits of N are 4,5 and of M are 5,4. For every tape 0<J<L. Y has
blocks L | Q-J | L/10-1, true width W=2m+d+1, first digit 1,
last digit 9, so all three are nonpalindromes.

THEOREM 2 (two simultaneous distinct scale roles).
Choose 1<=s<d/2, t=d-1-s. Let J=10^s+10^t, U=(J-11)/99,
m>=d+t+1. Since d is even, s,t have opposite parity. Expanding
(10^even-1)/99 and (10^odd-10)/99 gives alternating disjoint
binary supports, which are complementary under reflection in length
d-2. Thus U satisfies Theorem 1.
For k=s and k=t put r=m-k, P=10^r, C=L/10-1 and define
  A_k=Y+10^r-10^(m+d+k).
These are two distinct same-folded nonpalindromic representatives of
the ACTUAL integer Y, not replacements in its orbit.
Indeed the position r is in the zero padding of Y's low block, and
m+d+k = W-1-r is in the 9 padding of its middle block:
r>=d+1, r<m, d+k<=m-1. Transfer exactly one digit unit from
the latter to the former. There is no borrow, carry, center change
or width change. The digits at both ends are unchanged.
Using J*10^k=10^(2k)+L/10, expansion proves
  A_k=(P-1)((L+1)*10^(2k)*P-C).
Hence a single physical clock links BOTH signs at rank m to two
different minus ranks m-s and m-t; both representatives have exactly
the next value Z of the original Y. The aliases are a four-role
network, not a directed recurrent orbit. In particular no rank
increase in physical time is inferred from changing representatives.

THEOREM 3 (true next and immediate return obstruction).
For every tape, ordinary reversal of Y's padded blocks gives
  Z=F(Y)=(11L-99)Q^2+(10L-J-10 R_d(J-1))Q-99L/10.
In detail rev(Y)=(10L-100)Q^2+10L(Q-1-rev_m(J-1))+1,
where rev_m is padded and 10L rev_m(J-1)=10 R_d(J-1)Q.
Both Y and rev(Y) have width W and leading digits 1 and 9,
so Z has exact width W+1=2m+d+2, starts 1 and ends in exactly
d-1 zeros. It is nonpalindromic. The outer mirror-pair sums
of N,M are 9, of Y,A_s,A_t are 10, and of Z are 1.
Consequently Z cannot be same-folded as ANY of these source or
intermediate families, at ANY parameters. A direct reciprocal return
after the second physical clock is impossible.

Delayed-return search (finite, not an impossibility theorem).
The test is not a cap grid at target: if a future state has the same
fold as any N/M above then its literal next must be a Y, whose d is
recovered exactly from its trailing nines and m from its true width,
and whose entire U is recovered algebraically. Likewise a return
to any special dual-scale intermediate must have next equal to Z;
its d,m are recovered from trailing zeros and true width, then all
allowed complementary shifts are checked exactly. The loop checks
all these target parameter choices for each visited integer. Negative
result only applies to visited trajectories, not arbitrary future
times or arbitrary families.

Executed locally using Python 3, exact integer arithmetic:
504 arbitrary tape parameter cases, 84 special parameter cases,
168 rank aliases, 83018 subsequent physical steps. No matching
delayed target; one palindrome (d=4,m=7,s=1,clock=20, with initial
N at clock 0). Remaining sampled paths only finite safe prefixes.
Lean 4.19 unavailable in local runtime, so no Lean claim. This
is a distinct exploratory proof/checker, not a solution of P196.
No automation created or changed.
"""

from itertools import product

def rev(n): return int(str(n)[::-1])
def rpad(n,d): return int(str(n).zfill(d)[::-1])
def fold(n):
    a=str(n);return tuple(int(x)+int(y) for x,y in zip(a,a[::-1]))
def parameters(d,m,u):
    L=10**d;Q=10**m;J=99*int(u)+11
    B=[0]*d;B[0]=5;B[-1]=2
    c=[1,1]+list(map(int,u[::-1]))+[0]
    for i in range(1,d//2):
        B[i],B[-1-i]=(4,3) if c[i+1] else (3,4)
    B=int(''.join(map(str,B[::-1])));RB=rev(B);a=L-RB;D=RB-B-1
    assert D+rpad(D,d)==L-1-J
    N=(Q-1)*((a+1)*Q-B);M=(Q+1)*((RB+1)*Q-(B+1))
    Y=(L+1)*Q*Q-J*Q+L//10-1
    assert N+rev(N)==M+rev(M)==Y
    assert fold(N)==fold(M)
    assert len(str(N))==len(str(M))==2*m+d and len(str(Y))==2*m+d+1
    assert all(x!=rev(x) for x in (N,M,Y))
    Z=(11*L-99)*Q*Q+(10*L-J-10*rpad(J-1,d))*Q-99*L//10
    assert Z==Y+rev(Y) and len(str(Z))==2*m+d+2 and Z!=rev(Z)
    return N,M,Y,Z

def special(d,s):
    J=10**s+10**(d-1-s)
    assert (J-11)%99==0
    u=str((J-11)//99).zfill(d-2)
    assert all({a,b}=={'0','1'} for a,b in zip(u,u[::-1]))
    return u

def rank_alias(d,m,s,y):
    assert m>=d+s+1
    L=10**d;Q=10**(m-s);C=L//10-1
    a=y+Q-10**(m+d+s)
    assert a==(Q-1)*((L+1)*10**(2*s)*Q-C)
    assert len(str(a))==len(str(y)) and fold(a)==fold(y)
    assert a+rev(a)==y+rev(y) and a!=rev(a)
    return a

def is_Y(n):
    x=str(n); d=len(x)-len(x.rstrip('9'))+1
    if d<4 or d%2 or (len(x)-d-1)%2: return None
    m=(len(x)-d-1)//2
    if m<d:return None
    Q=10**m;L=10**d
    J,rem=divmod((L+1)*Q*Q+L//10-1-n,Q)
    if rem or J<11 or (J-11)%99:return None
    u=str((J-11)//99).zfill(d-2)
    if len(u)!=d-2 or any({a,b}!={'0','1'} for a,b in zip(u,u[::-1])):return None
    return d,m,u

def is_special_Z(n):
    x=str(n);d=len(x)-len(x.rstrip('0'))+1
    if d<4 or d%2 or (len(x)-d-2)%2:return None
    m=(len(x)-d-2)//2
    if m<d:return None
    for s in range(1,d//2):
        u=special(d,s);t=d-1-s
        if m<d+t+1:continue
        L=10**d;Q=10**m;J=99*int(u)+11
        if n==(11*L-99)*Q*Q+(10*L-J-10*rpad(J-1,d))*Q-99*L//10:return d,m,s
    return None

if __name__=='__main__':
    arbitrary=0;specials=0;aliases=0;steps=0;returns=[];pals=[]
    for d in range(4,16,2):
        for bits in product('01',repeat=(d-2)//2):
            u=''.join(bits)+''.join('1' if b=='0' else '0' for b in bits[::-1])
            for m in (d,d+1,2*d,3*d+1):
                _,_,y,z=parameters(d,m,u);assert is_Y(y)==(d,m,u);arbitrary+=1
        for s in range(1,d//2):
            t=d-1-s;u=special(d,s)
            for m in (d+t+1,d+t+2,3*d,4*d+1):
                _,_,y,z=parameters(d,m,u);specials+=1
                assert is_special_Z(z)==(d,m,s)
                for k in (s,t):rank_alias(d,m,k,y);aliases+=1
                n=z
                for clock in range(3,1003):
                    n+=rev(n);steps+=1
                    if n==rev(n):pals.append((d,m,s,clock));break
                    if (p:=is_Y(n)) is not None:returns.append(('Y',d,m,s,clock,p))
                    if (p:=is_special_Z(n)) is not None:returns.append(('Z',d,m,s,clock,p))
    print(dict(arbitrary=arbitrary,specials=specials,rank_aliases=aliases,physical_steps=steps,returns=returns,palindromes=pals))
