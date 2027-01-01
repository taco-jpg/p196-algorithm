# Q100 nonuniform defect tape: orientation obstruction and exact transport (2027-01-01)

Status: paper derivation and literal integer checks only; not a Lean 4.19 kernel-checked theorem, not a decimal existence certificate. Original decimal reverse-and-add throughout. No new branch or PR.

## Exact palindromic-product classifier

Let H>=1 have d digits h_i (little endian), D=10^d, N=99(H+1). Extend h by zero. The signed multiplication digits are s_i=h_{i-2}-h_i+9*[i<2], i=0..d+1. With b_0=0, b_{i+1}=1 iff s_i-b_i<0, the normalized digits are s_i-b_i+10b_{i+1}. Here b_1=b_2=b_{d+2}=0. Put W=sum_{j=1}^{d+1} b_j*10^(d+1-j), w_i=b_{d+1-i}. Reversal at padded width d+2 is 99(D-R_d(H)+W), by reversing the signed polynomial and the borrow correction. Actual width is d+2 or d+1. In the latter case divide padded reversal by 10. Thus full H'=D+H-R_d(H)+W; short H'=H+(D-R_d(H)+W)/10. The latter numerator is divisible by 10. W=0 iff h_i<=h_{i-2} for i>=2 (each parity lane is weakly decreasing from low to high).

Full N palindrome iff sum_i (C_i-9-w_i)10^i=0, C_i=h_i+h_{d-1-i}. Equivalently there exist bits a_i, a_0=a_d=0, with C_i-9=w_i+a_i-10a_{i+1}. Proof: peel a low coefficient modulo ten, carrying -a_i into the next coefficient; its adjusted range is [-11,9], so a multiple of ten must be -10 or 0. The terminal residual is zero. Conversely telescope. Hence C_i lies in {0,1,9,10,11}, and a_{i+1}=1 iff C_i<9. The required w_i is uniquely C_i-9-a_i+10a_{i+1}, including the terminal test. This is stronger than a sign-only test.

Short N palindrome iff 10H+R_d(H)-(D-10)=W. Use E_i=h_{i-1}+h_{d-1-i}-9*[1<=i<=d-1], i=0..d, with h outside its range zero and w_d=0. Same signed-normalization proof yields E_i=w_i+a_i-10a_{i+1}, a_0=a_{d+1}=0. Short H has leading digit 1, so E_0=E_d=1 and interior shifted sums again lie in {0,1,9,10,11}. In particular palindrome forces w_0=1. All these are exact at actual width, including zeros at the end of N.

## All-width counterexample: same entire defect AND borrow tape, different safety

For d=2k>=4 choose r=0,...,k-1. Set h_0=9,h_{d-1}=1. For j=1,...,k-1 put h_{2j-1}=2 if j<=r else 1, and h_{d-2j}=2-h_{2j-1}. These are all the parity-monotone (W=0) quotients with these endpoints and C=(10,2,...,2,10). Indeed the odd lane must be a weakly decreasing run of twos then ones, and reflection fixes the even lane. Each H has H>=10(D-1)/99+9, so 99(H+1) has full width d+2; both parity lanes decrease, so W=0. Current defect is (2*10^(d-1)+79)/9 >0, so all sources are nonpalindromic.

Exact physical next:
H'=2*10^(d-1)+8+2 sum_{j=1}^r (10^(2j-1)-10^(d-2j)).
N'=178*10^(d-1)+2*10^(d-2r)+20*10^(2r)+871.

For r<k-1 this is a palindrome: the prefix 178 and suffix 871 match, and the extra symmetric coefficients 2 at positions d-2r and 2r+1 cause no carry (r=0 changes the two 7s to 9s). For r=k-1 both extra coefficients hit an 8, causing carries; N'=18*D+1071, whose second and penultimate digits are 8 and 7. Thus even C, W, endpoint digits, full source width and full target width together do not determine next safety. The only surviving orientation in this whole family is maximal r.

Pivot to the maximal orientation, d>=6, P=10^(d-2). Its exact physical orbit after the source is
  N1=1800 P+1071
  N2=3501 P+1152
  N3=6012 P+2205
  N4=11034 P+4311
  N5=22374 P+47322.
Reversal of N4 uses true width d+3: R(N4)=11340P+43011. For d>=8 the caps of N5 are disjoint mirror words; d=6 gives 223787322, still palindrome. N1..N4 are not palindromes (N4 third digit 0 vs third from end 3). Thus this arbitrary-rank family dies by five actual steps, with d=4 maximal orientation left outside the five-step assertion. No limit argument from increasing rank yields an actual finite seed.

## Exact transport after the obstruction

The missing coordinate is anti-reflected orientation A_i=h_i-h_{d-1-i}, not merely a second color. For full sources, let c_0=0, t_i=A_i+w_i, c_{i+1}=floor((t_i+c_i)/10), z_i=t_i+c_i-10c_{i+1}. Then c_i in {-1,0,1}; H'=sum z_i 10^i+(1+c_d)D. If c_d=-1, H' has d digits (H'>H); otherwise H' has d+1 digits, leading 1+c_d. For same-width H', C'_i=w_i+w_{d-1-i}+c_i+c_{d-1-i}-10(c_{i+1}+c_{d-i}). For growing H', at 1<=i<=d-1,
C'_i=A_i-A_{i-1}+w_i+w_{d-i}+c_i+c_{d-i}-10(c_{i+1}+c_{d-i+1}).
Endpoints C'_0=C'_d=z_0+1+c_d. This first difference of orientation is necessary at every quotient growth.

For short sources, units of R_d(H) and W agree (divisibility by 10 above), so normalize t_i=h_i-h_{d-2-i}+w_{i+1}+[i=d-1] at the original d positions, with h_{-1}=w_d=0. The ordinary signed carries give exactly H'; H'>H and H'<D, because both N and R(N) are below 10^(d+1). No padding or arbitrary calendar is used. Recompute the multiplication borrows from the actual normalized quotient before applying the next safety test. This exposes the precise nonuniform derivative/borrow coupling needed for a new inductive inequality; no closure theorem has been found.

## Literal reproduction (independent of the symbolic proof)

```python
R=lambda n:int(str(n)[::-1])
count=0
for d in range(4,102,2):
    k=d//2;D=10**d;P=10**(d-2)
    for r in range(k):
        h=[0]*d;h[0]=9;h[-1]=1
        for j in range(1,k):
            h[2*j-1]=2 if j<=r else 1
            h[d-2*j]=2-h[2*j-1]
        H=sum(x*10**i for i,x in enumerate(h));N=99*(H+1)
        Q=N+R(N)
        assert len(str(N))==d+2 and N!=R(N)
        assert R(N)==99*(D-R(H))
        assert Q==178*10**(d-1)+2*10**(d-2*r)+20*10**(2*r)+871
        assert (Q==R(Q))==(r<k-1)
        if r==k-1 and d>=6:
            steps=[1800*P+1071,3501*P+1152,6012*P+2205,
                   11034*P+4311,22374*P+47322]
            for t,S in enumerate(steps):
                assert Q==S and (Q==R(Q))==(t==4)
                Q+=R(Q)
        count+=1
print("PASS",count)
```

Observed PASS 1274 exact rank/orientation checks. Lean executable unavailable in this session; no kernel verification claimed, no Lean source submitted as checked.
