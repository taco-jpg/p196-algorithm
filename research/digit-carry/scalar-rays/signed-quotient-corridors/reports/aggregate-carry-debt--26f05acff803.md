# Exact aggregate signed debt criterion (2027-01-01)

Status: mathematical derivation and executed independent arithmetic audits; no all-time witness, no Lean kernel replay. Pivot after the global six-digit exterior obstruction ab8e8f8c4f91e66a97920d12c78124966c3d4a7a. Definitions from d0c384a524a19522b45249c5908c39fd1d463bca. The known complete one-step palindrome criterion is recorded in reports/obstructions/finite-centres/palindrome-conditions-and-centre-paper.md; no novelty claimed for that criterion.

## 1. Aggregate signed debt is exactly physical carry charge

Let N=11K>0, N'=N+rev(N), K'=N'/11. Use true padded width M=width(N)-1, binary multiplication carries c, signed carries b, ordinary quotient addition carries u as in the earlier checkpoint. Let C=sum c_i, C'=multiplication carry count for K', B=sum b_i, U=sum u_i, and D=number of ordinary physical addition carries in N+rev(N), including any final overflow. Then B=U-C. Digit sum s satisfies

  s(N)=2s(K)-9C,
  s(N')=2s(K')-9C',
  s(K')=2s(K)-9(C+B),
  s(N')=2s(N)-9D.

Every equality uses the actual leading carry as a digit, and allows zeros on either end of the padded quotient. Eliminating digit sums gives the exact identity

  D = 2B+C' = 2U-2C+C'.

Thus B >= -floor(C'/2) always. More importantly,

  D>0 iff B >= -floor((C'-1)/2).

The right side is the sharp aggregate relaxation of the signed corridor for carry positivity; when C' is odd it is automatically satisfied. No pointwise T restriction or fixed center/width hypothesis is needed. The formula also equals C'+sum_{i=0}^M T_i. It is not a proof of positivity at all times.

## 2. Two-clock exact existential reduction

The established complete criterion says a palindrome image has either every original pair sum <=9 (flat, all D=0), or every pair sum in {0,11} (growth, outer sum 11). In the latter case N'=11*sum epsilon_i 10^i where epsilon_i=q_i/11 is a symmetric binary word with nonzero leading bit. Hence K' is a literal binary-digit decimal integer. Its product 11K' has all digits <=2, so the very next actual reverse-and-add has D'=0 and produces a palindrome. In particular every growth palindrome with a divisible-11 output has zero quotient multiplication charge; more generally any output quotient containing a digit >=2 excludes a growth palindrome.

Consequently for any positive N divisible by 11, an orbit with D_t>0 for all t has no palindrome at any positive time. Conversely, a palindrome-free orbit at positive times has D_t>0 for all t. For a time-zero-inclusive definition use the first successor as seed. Existence of any finite decimal Lychrel is equivalent to existence of one divisible by 11 with this property: widths are unbounded because the orbit is strictly increasing, increase by at most one, and the step from an even-width input is divisible by 11 by the alternating-digit congruence. Divisibility is then permanent.

Therefore it suffices AND is necessary to construct a finite positive quotient whose actual orbit satisfies the scalar strict debt bound at every clock; persistent C' alone, or C'+2B >=0, is not sufficient. This moves the induction target from simultaneous O(M) signed tests to one exact signed-charge inequality, with no weakening of the existential goal. No inferred periodic growth schedule or omitted intermediate step is permissible.

## 3. Sharp arbitrary-width negative-charge witnesses

For every r>=2 take K=1 followed by r copies of 8 and r+1 zeros. Its genuine product and successor are (exponents mean word repetition):

  N  = 20 7^(r-2) 68 0^(r+1)
  N' = 20 7^(r-1) 66 7^(r-2) 02
  K' = 1 8^r 7 8^(r-1) 2.

The first formula follows from ordinary multiplication by 11 with exactly r carries. For the step, every paired column sum is <=7 except the true center (8+8=16). Exactly one physical addition carry occurs there; the adjacent 6 absorbs it. The displayed N' follows by digit addition, and multiplying the displayed K' by 11 gives N'. Both product widths are 2r+3, both quotient widths 2r+2. In K', every multiplication column from index 1 through index 2r+1 emits a carry: units digit 2 with the next 8 initiates it, interior 8/7 pairs maintain it, and the leading 1 with its neighboring 8 and incoming 1 maintains the final carry. No carry out of the final padded zero. Thus C'=2r+1, D=1 and B=-r. This saturates the strict debt bound at arbitrary width, with arbitrarily negative total compensation, and the true next integer is not a palindrome. This is not the previous K_r nonclosure example. It demonstrates that even global nonnegative total B would discard genuine safely carrying transitions with arbitrarily negative B. It does not certify the family's later orbit or a renewal.

## 4. Executed audits

Independent Python integer reverse/add and literal multiplication/signed/physical carry recurrences: all 50,000 consecutive positive quotients, 3,000 seeded random quotients of widths 1..100, and 249 family parameters r=2..250 passed. In a separate audit of the first 4,000 actual clocks starting at N=7436 (the divisible-11 successor on the 196 orbit), B<0 on 1,077 clocks, minimum B=-71, minimum D=1, and C'=0 on 7 clocks. These observations neither prove all-time safety nor imply any sampled statistic holds globally.

## 5. Remaining constructive obligation

Find an actual returning finite grammar preserving the scalar strict debt margin, or a new invariant ensuring the margin independently of signed borrow locations. The previous depth-six pointwise obstruction does not exclude this exact aggregate criterion. No closed family was established; no proof of decimal existence or nonexistence, and no Lean 4.19.0 acceptance.

Reproduction (Python 3, standard library):
```python
import random,sys
sys.set_int_max_str_digits(0)
def rev(n): return int(str(n)[::-1])
def dig(n,m=None): return list(map(int,str(n).zfill(m or 0)[::-1]))
def sd(n): return sum(dig(n))
def audit(k):
 n=11*k; nn=n+rev(n); kk=nn//11; assert nn%11==0
 M=len(str(n))-1; a=dig(k,M); c=[0]
 for i in range(M+1): c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
 b=[0]; d=[]
 for i in range(M):
  z=a[i]+a[M-1-i]-9*c[M-i]+b[-1];b.append(z//10);d.append(z%10)
 assert sum(x*10**i for i,x in enumerate(d))+b[-1]*10**M==kk
 B=sum(b); C1=(2*sd(kk)-sd(nn))//9
 p=dig(n); carries=[0]
 for i in range(len(p)): carries.append((p[i]+p[-1-i]+carries[-1])//10)
 D=sum(carries); g=carries[-1]; assert D==2*B+C1
 assert D>0 if str(nn)!=str(nn)[::-1] else (D==0 or g==1)
 if g==0: assert (D==0)==(str(nn)==str(nn)[::-1])
 if g and str(nn)==str(nn)[::-1]: assert set(str(kk))<=set('01')
 if D==0 or (g and str(nn)==str(nn)[::-1]):
  nnn=nn+rev(nn); assert str(nn)==str(nn)[::-1] or str(nnn)==str(nnn)[::-1]
 assert (D>0)==(B>=-((C1-1)//2))
 return B,C1,D,g
for k in range(1,50001): audit(k)
rng=random.Random(196)
for _ in range(3000):
 w=rng.randrange(1,101); audit(rng.randrange(10**(w-1),10**w))
for r in range(2,251):
 k=int('1'+'8'*r+'0'*(r+1));assert audit(k)==(-r,2*r+1,1,0)
 assert (11*k+rev(11*k))//11==int('1'+'8'*r+'7'+'8'*(r-1)+'2')
print('50000 exhaustive small + 3000 random + 249 sharp family audits passed')
n=7436; neg=0; lowest=0; minD=10**9; zeroC=0
for t in range(4000):
 B,C,D,g=audit(n//11); neg+=B<0; lowest=min(lowest,B);minD=min(minD,D);zeroC+=C==0;n+=rev(n)
print('4000 actual orbit clocks',neg,lowest,minD,zeroC)
```
