# Signed mixed-precision middle-amplitude reset

This is an exact original decimal arithmetic finite-component construction,
**analytic + independent literal checker**, not a Lean theorem or all-time
recurrence. It uses the previously kernel-checked TripleFactorInjection
component edge for lambda=2. No scaling covariance is claimed.

Write X=10^s, U=X/10, T=10^h, M=T^2-1. Throughout the first construction
s>=3,h>=s+3, lambda in {2,3,4}, Q_lambda=M(T^2-lambda*T+1).
Let N(A,B,r)=M[A(T^2+1)-B*T/10^r], where the exponent h-r is nonnegative;
this is an integer. All listed numerical identities refer to genuine
canonical reverse-and-add F.

## Exact signed pulse reversal with variable precision

For alternating signed pulses
n=A(10^w-1)-B(10^v-10^u), 0<u<v<w, A>0,B>0,
let d=digits(A-1), let c be a padded width for B-1 with 0<B<=10^c.
Assume A<=10^u, B<=10^(w-v), B-1<10^(v-u), d,c fit their respective
spaces, and A-1 has genuine nonzero top width d.
Its exact literal low-to-high blocks are
( u, 10^u-A ), ( v-u, B-1 ), ( w-v, 10^(w-v)-B ), ( d, A-1 ).
The middle B-1 is padded through its full block. Put
Phi_j(C)=10^j-rev_j(C-1), where rev_j is padded decimal reversal.
Reversing the displayed normalized blocks and cancelling the two full
9-stocks gives exactly
rev(n)=Phi_d(A)(10^w-1)
       -Phi_c(B)(10^(w-u+d-c)-10^(w-v+d-c)).
The exponents are actual positions after reversing the true width w+d,
not an unjustified uniform block reversal. This specializes to N with
w=4h,u=h-r,v=3h-r: the inner reflection is shifted relative to the
source by 2r+d-c. At alignment 2r+d-c=0, the actual response is
F(N(A,B,r))=N(A+Phi_d(A), B+Phi_c(B), r).

For the initial source n0=(X-1)Q_lambda, use A=X-1,B=lambda*(X-1),r=0,
d=s,c=s+1. All block guards hold for the stated separated domain. The
normalized block reversal gives Phi_s(A)=X/10+1 and
Phi_(s+1)(B)=lambda*X+11-lambda. The reflected inner pulse is shifted
left one decimal position. More generally if positions shift, the two
contributions are added at their common lower exponent; no multiplication
by a power of ten is assumed to be a component operation.

## Three exact clocks and residual resets

Set
A=11X/10, B0=11lambda*X-11lambda+11,
p=121lambda-110, q=1111-121lambda,
A1=A+99, B1=pX+q,
A2=2A+88, V=1122-242lambda, B2=2pX+V.

Then n1=F(n0)=N(A,B0,1), n2=F(n1)=N(A1,B1,1),
n3=F(n2)=N(A2,B2,1). The corresponding precisions of (A,B) are
(s+1,s+2) at n1 and (s+1,s+3) at n2. Hence n1 inner reflection
moves right one position, n2 reflection aligns. Explicit padded cap
reversals are:
Phi_(s+1)(A)=99,
R_(s+2)(B0-1)=(111-11lambda)X+11lambda-110,
Phi_(s+1)(A1)=A-11.
For lambda=2,3,4 respectively,
B1-1 has high/low three-digit blocks (132,868),(253,747),(374,626)
(separated by s-3 zeros); its padded reversal has blocks
(868,231),(747,352),(626,473).
These give the asserted B2 constants 638,396,154.

At alignment, replacing A or B with a value of the same padded precision
and identical signed reversal difference C-1-rev(C-1) preserves its
actual response C+Phi(C). The top amplitude must retain true width;
the inner amplitude may be smaller than its padded width.

A1-1 and 2A-1 both have diff 87-78X/10. For lambda=2, B1-1 and
264X-1 both have diff 637-736X. Hence the exact samefuture repick
N(2A,264X,1)=(22X/10)Q_12. Also B=638 has that same padded difference,
giving a bounded residual perturbation of the main M4h carrier.

For all lambda=2,3,4 there is an exact **residual reduction**:
B*=22(lambda-1)X + (902-22lambda), A*=2A.
Indeed in the three cases choose high/low three-digit blocks of B*-1
respectively (022,857), (044,835), (066,813). The signed mirrored
digit differences equal those of B1-1. Thus
F(N(A*,B*,1))=n3.
The main coefficient decreases lambda by 1 with fixed residual
858,836,814, respectively. For lambda=3,4 this repick equals
2 F((X-1)Q_(lambda-1)) - 858*(T/10)*M, an exact universal residual.

**No pure lambda3->23 or lambda4->34 claim**: those tempting pure trailing
repicks fail by a residual 99. Only pure lambda2->12 is asserted here.

All n0 have true width 4h+s; n1,n2,n3,repicks have width 4h+s+1.
The separated literal block bounds establish width through the actual top
A-1, and actual nonpal by unequal top/low cap reversals (for n0 leading9
units1, n1 leading1 units0). In n2/n3 the high A1-1 / A2-1 differs
from the reversal of the low d digits by 110; for 2A repicks the
trailing-zero top-cap pattern differs from the reversed low block.
The signed pulses are separated and the guards preclude digit borrowing
across an unintended block. All checks can be made directly with the
displayed normalized block word, including the smaller padded B.

## First outer precision event for lambda4

For this extension strengthen s>=6,h>=s+5. No indefinite ordinary
horizon is used: this ends at the first growth of the outer amplitude's
precision and its exact samefuture repick.

The continuation of lambda4 from the above n2/n3 is
n4=N(44U+66,1397X-693,1),
n5=N(88U+22,17930X-3861,2),
n6=N(176U-66,34760X+3168,2).
At n4 the inner precision is s+4 whereas outer is s+1; its reflected
pulse shifts left one, giving the n5 combined coefficient.
Explicit Phi_(s+4)(1397X-693)=3960X+3069, since the padded reversal of
1397X-694 is 6040X-3069. At n5 the inner precision s+5 aligns with
offset r=2; Phi_(s+5)(17930X-3861)=16830X+7029.
The outer Phi increments are, successively, 22U-22, 44U-44, 88U-88,
as obtained by reversing the displayed cap-minus-one words.
Thus both equations for n5,n6 follow from the signed block oracle.
At n6 the outer true precision grows to s+2, the inner remains s+5;
its reflected support now shifts right one.

The exact next common value is
n7=N(836U+363,273460X-64262,2).
Outer signed difference for n6 is -164U+362, unchanged by
A*=173U+734. Inner response is now B+10Phi_(s+5)(B).
Take B*=3460X+38: the difference B-B*=3130(10X+1) is a literal
digitwise subtracted shifted-palindrome mask S with S=10 rev_(s+5)(S).
It therefore preserves B+10Phi exactly. The repicked n6*=N(A*,B*,2)
shares n7 and has the same actual width and safety. Equivalently
n6*=M[A*(T^2-2T+1)+146762*T/100].
This restores the main lambda from 4 to 2 with a fixed residual and
gains two physical digits relative to n0. It is **not an all-time
recurrence**: both the outer cap and residual have changed and no
successive rank/precision closure has been shown.

True widths at n0..n7 are
4h+s, (4h+s+1 repeated n1..n5), (4h+s+2 repeated n6,n7).
The n6* width is 4h+s+2. Nonpal follows from differing outer cap
reversal digits/units in the exact normalized words; the independent
literal checker verifies every listed intermediate and repick.
