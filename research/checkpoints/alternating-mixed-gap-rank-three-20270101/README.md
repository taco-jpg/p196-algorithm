# Alternating mixed-gap rank-three collapse

2027-01-01 Pacific. PAPER PROOF + executed exact integer/symbolic controls. Lean source draft only. No Lychrel existence theorem. Distinct from the fixed H,X regulator.

## General physical transfer

Let r>=4, B=10^r, Y=10B^2, m>=1, a[0..m], b[0..m-1] in 1..9. U(a)=11aB+100-11a. Actual N=U(a[m])Y^m+sum_{j<m}(U(a[j])+B U(b[j]))Y^j. Raw offsets alternate gaps r,r+1. At an r-gap a->b the two outgoing carries both equal [a>=b], from raw digits 10+a-b,9+a-b. At an r+1-gap b->a' the one outgoing carry is [b>=a']; the next digit absorbs it. Carry regions are disjoint, top/bottom two digits unchanged, true width L=m(2r+1)+r+2. Source safe: leading two equal, reversed trailing two unequal.

If Q is the raw digit polynomial, normalized D=Q+(z-10)C with one monomial z^i for every outgoing carry. Reflect at true width L: rev(N)=Q*(10)-99 sum_i 10^(L-2-i). No quotient approximation. For each k<m, j=m-1-k, dlt=a[k]-a[m-k], A=[a[j]>=b[j]], C=[b[j]>=a[j+1]], set
```
alpha=11b[k]+1090-110b[j]-1089A
beta=209+11dlt-11b[k]+110b[j]-99C
gamma=100-11dlt
alpha=10t_k+d_k, 0<=d_k<=9 (Euclidean)
D_k=d_k B^2+beta B+gamma+t_(k-1), t_-1=0
H=(109+11delta)B+100-11delta+t_(m-1), delta=a[m]-a[0]
F(N)=H Y^m+sum D_k Y^k.
```
Reflected r-gap correction -1089 B^2 Y^k and r+1-gap correction -99 B Y^k give this expansion. Bounds t in [-98,107], beta in [33,1276], gamma in [12,188] ensure 0<=D_k<Y. True width L+[delta>=0]. For delta>=0 target safe: leading 1, units delta; delta=1 has leading 12 and trailing 11 by actual raw cap pair sums 11,10. Constant a,b yield three nonlinear modes. With alpha=1090-99b-1089[a>=b], beta=209+99b-99[b>=a], alpha=10t+d, target is (109B+100+t)Y^m+(dB^2+beta B+100+t)(Y^m-1)/(Y-1)-t. Fixed b and comparison class give exact same-next coalescence.

## Actual arbitrary-rank collapse

k,m>=1; X=1000^(k-1), B=10000X, Y=10B^2=1000^(2k+1).
```
P=28+28400(X-1)/999; RP=82X+482(X-1)/999
Q=48+41900(X-1)/999; RQ=84X+914(X-1)/999
U(a,p)=11aB+100p+100-11a
N=[U(2,P)+B U(1,Q)](Y^m-1)/(Y-1)+U(2+delta,P)Y^m
0<=delta<=7.
```
P=(284)^(k-1)28 and Q=(419)^(k-1)48; padded true reversals RP,RQ. Units 8 ensure all two-contact carries stop. Even->odd r contacts carry twice, odd->even r+1 contacts never carry. For delta=0 exact reflected expansion yields T=109B+100(1+P+RP), C=-98B^2+(308+100Q+1000RQ)B+100(1+P+RP), F(N)=TY^m+C(Y^m-1)/(Y-1).
```
999*100(1+P+RP)=11080000X+8900
999*(308+100Q+1000RQ)=89020000X-1108
999*C=-8900(Y-1)
999*T=1099990000X+8900.
```
High-cap skew preserves all contact carries and contributes 11delta(B-1)(Y^m-1). Therefore the original, literal decimal step is
```
F(N)=(1099990000 X Y^m+8900)/999+11delta(B-1)(Y^m-1).
```
Both endpoints safe and actual width gains 1, as above. Delta=0 is NOT a renewal: for e=k-1+(2k+1)m target word 110(109)^e1100, next actual word 111(299)^e2111, a palindrome for all e. For delta>0 the physical collapse retains two distinct marker layers. Let x=k-1, b=(2k+1)m-x, Z=1000, A=Z^x,C=Z^b. Target numerator over 999:
```
(1099990000+109890000delta) A^2 C
-10989delta A C-109890000delta A+8900+10989delta.
```
Delta=1 actual word: 1 211 (091)^x 080 (091)^((2k+1)m-3) 090 981 (091)^x 111. This is an exact reachable rank-three three-band family with distinct marker phases and genuine width growth, not a closed recurrence.

## Checks and limits

1729 independent literal checks of general transfer/width/safety PASS. One-parameter exact symbolic family evaluator and two-parameter full-word rational polynomial evaluator (local source packet) derive literal digit decompositions, prove coefficient identity before reversal, reverse every cap and motif, and derive finite common safety thresholds by monomial dominance. Delta=1 had no exact shift return or marker loss through 500 symbolic edges. A derived 28-branch rank-three skew study had 9612 distinct shift classes with no return, unequal-clock cross-coalescence or marker loss before stated stopping horizons (400 edges or earlier all-large palindrome). These are finite symbolic prefixes with thresholds growing, NOT all-time safety or exclusion. Lean draft arithmetic core only, no local Lean executable. Full physical carry/reversal theorem remains paper proof. No scheduled tasks or slots modified. Missing: actual regeneration of finite stock, recursive rank return, or a nonperiodic all-time invariant.
