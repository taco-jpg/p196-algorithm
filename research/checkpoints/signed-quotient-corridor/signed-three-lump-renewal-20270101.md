# Signed three-lump exact renewal and autonomous middle-complement law

2027-01-01. Paper derivation plus executed independent arithmetic and finite search, not a Lean kernel result or a decimal Lychrel witness. This is a constructive pivot after the global nonnegative signed corridor exclusion (ab8e8f8c4f91e66a97920d12c78124966c3d4a7a), aggregate debt reduction (d35c58a15d09f34f18500199c1b4a228e2fca413), and stationary suffix short-clock exclusion (5aca8ba572ad0a6e759e2f84de354c6c088eac68). It uses signed polynomial coefficients, not a local staggered-wall graph or a positive sparse-power ansatz.

## 1. Literal finite arithmetic at every sufficiently large gap

Let x=10^r, d=10^p, r>p>=1, and N=A*x^2+B*x+C. A is positive; B,C are signed integers. Put e=[C<0], f=[B<0 or (B=0 and C<0)]. Assume

    d/10 <= A-f < d, |C| < d, -d < B-e < d.

Let R_p denote literal p-digit padded reversal on [0,d). The true canonical width of N is 2r+p. In ordinary base-ten subtraction/normalization the three p-digit blocks (top to bottom) are A-f, (B-e) mod d, C mod d. The gap between bottom and middle is uniformly 9 iff e=1; the gap between middle and top is uniformly 9 iff f=1. This follows by Euclidean division of the bottom coefficient by x, then division of the adjusted middle coefficient by x. These are actual finite digits, with no assumed external carry or omitted center.

Reversing the two gaps of length r-p contributes e*(x^2-d*x)+f*(x-d), and reversing the three p-digit blocks contributes their padded reversals in reverse order. Consequently the EXACT polynomial identity is

    rev(N) = U*x^2+V*x+W
    U = R_p(C mod d)+e
    V = R_p((B-e) mod d)+f-d*e
    W = R_p(A-f)-d*f.

The genuine next triple is (A+U,B+V,C+W). Its actual width grows by one iff A+U-f' >= d, where f' is computed from the next middle and bottom coefficients in the same way as f. For a finite proposed control trace choose r larger than all p encountered and sufficiently large compared to the absolute coefficients; the bottom partial sums cannot cross a block boundary except via the displayed sign bits. If the successor is outside the stated admissible domain, do not use this restricted formula again until a separately proved new representation is available.

This accounts for both true center parities and actual overflow, including A=d in the negative-upper-gap representation. It is a full finite-integer map, not just a limit on leading/trailing streams.

## 2. Exact constructive macro certificate

Suppose there is a finite admissible sequence of T genuine transitions starting from (A,B,C,p) whose final triple and p are

    (10^(2h)*A, 10^h*B, C, p+2h), h>=1.

Then for all sufficiently large r the T-step actual successor of N_r is N_(r+h). If each phase has a nonzero polynomial difference between its triple and its own reverse triple, all those phases are nonpalindromic for all sufficiently large r: each nonzero polynomial has finitely many roots, and there are finitely many phases. Choose an integer r above every exceptional root and every needed width bound. Induction gives an actual positive finite decimal Lychrel seed with a true center and physical clocks. Divisibility by 11 of N_r is exactly A+(-1)^r*B+C=0 mod 11. Even if the starting triple is not divisible by 11, positive macro growth ensures that a future actual even-width input occurs, and its successor is divisible by 11; this divisibility then persists. For a directly divisible seed one can impose the displayed congruence.

No such closed macro was found. This is a sufficient exact certificate format, not an assertion that one exists.

## 3. A global sign lock within this grammar

If B>=0 and C>=0, then e=f=0, B'=B+R_p(B)>=0, and C'=C+R_p(A)>C. If B<=0 and C<0, then e=f=1 and B'=B+R_p((B-1) mod d)+1-d<=B<=0, while C'=C+R_p(A-1)-d<C. The signs are preserved for every subsequent admissible clock, and C is strictly monotone. This persists through rescaling by positive powers of ten. Neither sign region can occur at any phase of an admissible closed macro with C returning. In particular B=0 is excluded; the remaining possibilities are B>0,C<0 or B<0,C>=0. During a fixed-sign run in the latter two regions C moves strictly towards the opposite sign (with zero allowed only when B<0). Any recurrent candidate must genuinely switch the middle and tail sign regions, rather than merely keep a static zero/nine corridor.

The two-cap case B=0 is therefore excluded for every T and every growth amount within this domain, including signed bottom caps. Unlike the previous bounded-positive-digit-sum argument, this also covers the long-9 gap of a negative cap.

## 4. Autonomous middle law; exact valuation and scaling interface

In the remaining opposite-sign region let z=|B|, y=z-1, sigma=sign(B). For B>0,C<0 the middle update is B'=B+R_p(B-1)-d. For B<0,C>=0 use R_p(d-z)=d-1-R_p(z-1), yielding exactly the opposite signed expression. Thus

    B' = sigma * F_p(z),   F_p(z)=y+R_p(y)-(d-1).

This is independent of A,C except for the prerequisite sign region. A closed macro must in particular solve the one-dimensional returning middle equation B_T=10^h B_0 under the actual width sequence. For even p, F_p(z)=0 mod 11 (since y+R_p(y) and d-1 are divisible by 11); for odd p, F_p(z)=2z mod 11, using 10=-1 mod 11. Hence every positive-growth closed macro has B=0 mod 11 at every phase: an even p occurs somewhere in the physical width sequence, divisibility is then preserved by every subsequent middle update and by the factor 10^h when identifying the next lap (invertible mod 11).

Write y as exactly p digits y_i, little endian. The polynomial F has signed symmetric coefficients y_i+y_(p-1-i)-9 in [-9,9]. For F nonzero, its 10-adic valuation is exactly the number k of consecutive outer complementary digit pairs (sum nine), counted from the exterior to the first failure. Proof: the constant coefficient is in [-9,9], so divisibility by ten is equivalent to its being zero, and symmetry makes the top coefficient zero at the same time. Strip both and divide by ten; iterate. If every pair is complementary then F=0, and conversely the same argument recursively forces all coefficients to vanish when F=0. In the nonzero case let u be the central p-2k digit word after stripping. Then

    F_p(z)=10^k * (u+R_(p-2k)(u)-(10^(p-2k)-1)).

In particular the last clock of any growing middle return has exactly v10(B_0)+h complementary outer pairs before its first defect. This yields a width-independent renormalization constraint for future searches: a genuine renewal must regenerate h additional complementary outer pairs in the middle cap, not just achieve a sign alternation. This signed middle law does not require a local wall graph, pointwise nonnegative quotient borrows, a guessed clock, or an approximate center.

## 5. Executed exploration and independent audit

C++17 exhaustive root enumeration for d=10 and d=100 over A in [d/10,d] and B,C in [-d+1,d-1], plus 2,000,000 fixed-seed samples at d=1000. For each admitted root, follow actual polynomial transitions until sign lock, symbolic palindrome, an admissibility exit, an 80-clock cutoff, or growth exceeds 12. At every state after a step with positive even growth <=12, test the exact middle-return equality first; then head and tail equalities. The search permits all literal initial residues (not only divisible 11), and does not prescribe the growth calendar. A sign lock/palindrome excludes an admissible closed safe macro. An admissibility exit is outside this restricted grammar, not an exclusion of an alternative physical representation. Growth-limit exits are unresolved for longer macros. No middle return was observed, let alone a full return.

    D     trials   valid    transitions lock    invalid palindrome limit timeout middle headmiddle tailmiddle full
    10    3610     3168     4127        2329    52      787        0     0       0      0          0          0
    100   3603691  3555180  4755870     3216743 2385    332308     3744  0       0      0          0          0
    1000  2000000  1997260  2830091     1929925 122     66876      337   0       0      0          0          0

Independent Python audited 69,008 literal finite integer reversals/additions and true width changes (two gap widths per valid random triple), 17,229 sign-lock transitions, 17,275 middle-law and modulo-11 transitions, and all 111,110 positive z values for p=1,...,5 for the exact valuation/stripping law. All passed. The finite searches neither prove an infinite invariant nor rule out every middle return at arbitrary cap precision/clock count. No Lean executable was present. P196 remains unresolved.

Reproduce with C++17 -O3 and Python 3. The C++ search output's 'maxlimitclock' is 0,30,37 for the three rows respectively. Source follows.

```cpp
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <random>
using I=long long;
I rev(I a,I d){I v=0;for(I j=1;j<d;j*=10){v=v*10+a%10;a/=10;}return v;}
I mod(I a,I d){return (a%d+d)%d;}
struct S{I a,b,c,d;};
bool reverse_poly(S s,S &r){auto [a,b,c,d]=s;I e=c<0,f=b<0||(b==0&&c<0);if(a-f<d/10||a-f>=d||std::abs(c)>=d||b-e<=-d||b-e>=d)return false;r={rev(mod(c,d),d)+e,rev(mod(b-e,d),d)+f-d*e,rev(a-f,d)-d*f,d};return true;}
bool eq(S s,S t){return s.a==t.a&&s.b==t.b&&s.c==t.c&&s.d==t.d;}
bool locked(S s){return (s.b>=0&&s.c>=0)||(s.b<=0&&s.c<0);}
bool step(S &s){S r;if(!reverse_poly(s,r))return false;s.a+=r.a;s.b+=r.b;s.c+=r.c;I f=s.b<0||(s.b==0&&s.c<0);if(s.a-f>=s.d)s.d*=10;return true;}
int main(){std::mt19937_64 rng(196);for(I d:{10,100,1000}){I valid=0,lock=0,exit=0,limit=0,unsafe=0,timeout=0,mid=0,headmid=0,tailmid=0,ret=0,maxclock=0,trans=0;I trials=d<=100?(d-d/10+1)*(2*d-1)*(2*d-1):2000000;for(I i=0;i<trials;i++){I a,b,c;if(d<=100){a=d/10+i/((2*d-1)*(2*d-1));b=(i/(2*d-1))%(2*d-1)-d+1;c=i%(2*d-1)-d+1;}else{a=d/10+rng()%(d-d/10+1);b=(I)(rng()%(2*d-1))-d+1;c=(I)(rng()%(2*d-1))-d+1;}S root={a,b,c,d},s=root,r;if(!reverse_poly(s,r))continue;valid++;bool ended=false;for(int t=1;t<=80;t++){if(!reverse_poly(s,r)){exit++;ended=true;break;}if(eq(s,r)){unsafe++;ended=true;break;}if(locked(s)){lock++;ended=true;break;}step(s);trans++;I ratio=s.d/d;if(ratio>1000000000000LL){limit++;maxclock=std::max(maxclock,(I)t);ended=true;break;}if(ratio>=100){I k=1;while(k*k<ratio)k*=10;if(k*k==ratio&&s.b==k*b){mid++;headmid+=s.a==ratio*a;tailmid+=s.c==c;if(s.a==ratio*a&&s.c==c){ret++;printf("RETURN %lld %lld %lld %lld t=%d ratio=%lld\n",a,b,c,d,t,ratio);}}}}
if(!ended)timeout++;}
printf("D=%lld trials=%lld valid=%lld transitions=%lld lock=%lld invalid=%lld palindrome=%lld limit=%lld timeout=%lld middle=%lld headmiddle=%lld tailmiddle=%lld return=%lld maxlimitclock=%lld\n",d,trials,valid,trans,lock,exit,unsafe,limit,timeout,mid,headmid,tailmid,ret,maxclock);}}
```

```python
import random
from collections import Counter
rng=random.Random(196)
def rv(a,p):return int(str(a).zfill(p)[::-1])
def rep(a,b,c,p):
 d=10**p;e=int(c<0);f=int(b<0 or (b==0 and c<0))
 if not (d//10<=a-f<d and abs(c)<d and -d<b-e<d):return None
 return rv(c%d,p)+e,rv((b-e)%d,p)+f-d*e,rv(a-f,p)-d*f

def locked(b,c):return b>=0 and c>=0 or b<=0 and c<0
ncheck=middle=val=locks=0
for i in range(35000):
 p=rng.randrange(1,11);d=10**p;a=rng.randrange(d//10,d+1);b=rng.randrange(-d+1,d);c=rng.randrange(-d+1,d);out=rep(a,b,c,p)
 if out is None:continue
 for r in [p+1,p+4]:
  x=10**r;n=a*x*x+b*x+c;m=int(str(n)[::-1]);assert len(str(n))==2*r+p
  assert m==out[0]*x*x+out[1]*x+out[2];aa,bb,cc=[u+v for u,v in zip((a,b,c),out)];nn=n+m;ff=int(bb<0 or (bb==0 and cc<0));assert len(str(nn))==2*r+p+int(aa-ff>=d);ncheck+=1
 if locked(b,c):
  assert locked(bb,cc) and (cc>c if c>=0 else cc<c);locks+=1
 elif b:
  z=abs(b);y=z-1;F=y+rv(y,p)-(d-1);assert bb==(1 if b>0 else -1)*F
  if p%2==0:assert bb%11==0
  else:assert (bb-2*b)%11==0
  middle+=1
for p in range(1,6):
 d=10**p
 for z in range(1,d+1):
  y=z-1;s=str(y).zfill(p);F=y+rv(y,p)-(d-1)
  k=0
  while k<p and int(s[k])+int(s[-1-k])==9:k+=1
  if k==p:assert F==0
  else:
   assert F!=0
   v=0;u=abs(F)
   while u%10==0:v+=1;u//=10
   assert v==k
   if k:assert F==10**k*(int(s[k:p-k])+rv(int(s[k:p-k]),p-2*k)-(10**(p-2*k)-1))
  val+=1
print('literal original reverse/add+width checks',ncheck,'sign-lock checks',locks,'middle recurrence and mod11 checks',middle,'exhaustive valuation checks',val)
```
