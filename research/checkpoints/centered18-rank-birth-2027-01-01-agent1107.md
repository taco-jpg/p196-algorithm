# Centered-18 rank birth, reservoir exhaustion, and delayed-contact cap recurrence

2027-01-01, Serotine researcher 1107. Scope: independently assigned nonstationary centered-18 rank birth, not the P53 timer, inverse A wire, or strict anti-overlap guard graph. Analytical checkpoint only: no Lean compilation or kernel acceptance; P196 existence remains unresolved. Original decimal reverse-and-add throughout.

## Exact consumption and alias horizon

Let R(n)=n+rev(n), L=digits(n), B=length of the maximal symmetric all-9 center (0 if absent). For nonpalindromic n with B>0, let h=(L-B)/2, and c be the actual low-side carry entering the center. Raw pair sums there are 18. F (no width growth) gives B'=B for c=1, max(0,B-2) for c=0. G (width +1) gives B'=B-1. Proof: the first center digit is 8 or 9 according to c, all later center digits are 9. With t<18 the neighboring raw sum, the high-side adjacent output can be 9 only for t=8 (since its incoming carry is 1); this forces c=0. Consequently F cannot extend the center and G cannot retain more than B-1 centered digits. The B=1 G case gives zero. While B remains positive, rank m=(L+B)/2 stays fixed for F1/G and drops by 1 for F0. Every G consumes a digit. An indefinitely positive reservoir is impossible in an infinite orbit, because n<R(n) and widths are unbounded.

If R(x)=R(z)=y and all three B values are positive, m(x),m(z) are each m(y) or m(y)+1. An alias gaining one rank loses it at the common successor; no extra genuine clock is obtained. Also, a number N=A(10^m-1)=A'(10^j-1) with 0<A<10^m, 0<A'<10^j has a unique rank. For j>m, g=gcd(m,j) divides j-m, and (10^j-1)/(10^g-1) divides A and is at least 10^(j-g)>=10^m, contradiction. This rules out rank-changing bounded-cap factor aliases themselves, but not delayed actual rank resets.

## Genuine births and safe same-next family

Output 9 columns allow exactly raw/carry triples (18,1,1),(8,1,0),(9,0,0). Thus a consecutive output-9 word has raw form 18* [optional 8] 9*. A centered output word in F, or its symmetric overlap of length B'-1 in G, has constant raw sum if its symmetric overlap length >=2. For a birth B=0 -> B'>=3, that constant must be 9; the source width is even. With maximal raw-9 center length a even and incoming carry zero, F produces B'=a; G produces B'=a-1. At the high adjacent boundary the carry is zero and the raw sum is not 9, so no extension is possible. The small odd-source exceptions are F birth B'=1 (center raw8, incoming1), G birth B'=2 (central raw8, adjacent raw9, incoming1 at raw8).

For any even a>=2 let Q=10^(a+2). X_a has digits 54 + 4^(a/2) + 5^(a/2) + 45. Its folded raw state is (10,8,9^(a/2)); literal R(X_a)=Y_a=109Q-10. Y_a has maximal B=a-1 and anti-reflected prefix (1,9,17). Z_a=110(Q-1) has same folded raw state, and R(Y_a)=R(Z_a)=209(Q-1). This is same-next coalescence, NOT Y->Z forward. X, Y, Z, and the common successor are nonpalindromic by their endpoint digits (X has distinct inner mirrored 4/5). This is an all-width birth, not a bounded-root recurrence.

More generally, for a raw-9 birth with source outer folded prefix u of length h, H=10^h, P=high-order raw value of u, J=low-order raw value of u, the source raw center has even length a, new rank m=h+a, J<H (incoming0), and Y=(P+1)10^m-(H-J). Immediate divisibility by 10^m-1 would imply P+J=H-1 (using bounds P<=2H-2, J<H). Since the coefficients u_i+u_rev_i-9 form a symmetric signed word bounded between -9 and 27, a nonzero outermost coefficient divisible by ten cannot be canceled by the smaller powers (bound 27/9=3). Thus all sums equal9, all raw digits <=9, and Y is palindrome. A safe birth can reembed via same-next, not by immediate direct factorization at its new geometric rank.

## Immediate renewal obstruction at canonical depletion contact

At width 2m, a fully exhausted canonical anti factor has anti-reflected folded q of length m. Suppose it has a raw-9 suffix of length k>=1, with incoming0, and is not all9. Anti-reflection forces q=9^k V 9^k; v=|V|, m=v+2k; first raw entry of V >=10 and last <=8. Let t=10^k, H=t*10^v, and high-order raw value of V be 10^v+D, 0<=D<=10^v-2. Its reverse raw value is 2(10^v-1)-(10^v+D). The outer prefix 9^k V has P=H+D, J=(t-1)+t*(10^v-2-D); therefore H-J-1=t(D+1).

The genuine birth Y has width 2m+1, B=2k-1, new geometric rank M=m+k, outer cap width h'=v+k+1, and Y=X*10^M-A where X=H+D+1, A=t(D+1)+1. P=X-1 and A-1 must satisfy P+rev_(h')(P)=A-1+rev_(h')(A-1) for immediate anti-prefix reembedding. Exact padded reversal gives
t*[10^v+10 rev_v(D)-(D+1)] = 10 rev_v(D+1)-(D+1).
Modulo 10 forces D+1=0 mod10; rev_v(D)>=9*10^(v-1). LHS>90*10^v while RHS<10*10^v. Impossible. No immediate higher-rank reembedding at this canonical depletion contact. Delayed contacts remain open.

## Delayed-contact pivot: exact changing-cap algebra

For any positive stock, n=X*10^M-A, H=10^h, M=h+B, X-1 has h digits, 1<=A<=H. The low suffix is H-A. Direct reversal (padded at true h) yields
 X'=X+H-rev_h(A-1),
 A'=A+H-rev_h(X-1).
 Then R(n)=X'*10^M-A'. If X'>H, G: h+=1, M unchanged, B-=1. Else if A'>H, F0: h+=1, M-=1, B-=2, X' is replaced by 10X' (exact same integer); otherwise F1: h,M,B unchanged. Only retain a positive B phase. An actual anti factor at the current rank is X'=A'. A same-next anti reembedding is equivalently equality of the h-digit mirrored raw sums of X-1 and A-1, hence equality of the updated caps (with exact horizon orientation). Need a delayed-contact solution with M>original m, followed by a regenerative multiplier condition and nonpal safety at all clocks. No such closed induction established.

## Reproducible arithmetic replay (Python, not Lean)

```python
from itertools import product

def R(n): return n+int(str(n)[::-1])
def B(s):
    i=(len(s)-1)//2; j=len(s)//2
    while i>=0 and s[i]==s[j]=='9': i-=1; j+=1
    return max(0,j-i-1)
def q(s): return [int(a)+int(b) for a,b in zip(s,s[::-1])]
def a9(s):
    r=q(s); i=(len(s)-1)//2; j=len(s)//2
    while i>=0 and r[i]==r[j]==9: i-=1; j+=1
    return max(0,j-i-1)
counts=[0,0,0]; births=[0,0,0]
for n in range(1,300001):
    s=str(n); t=str(R(n)); l=len(s); b=B(s); d=B(t); g=len(t)-l
    if s==s[::-1]: continue
    if b:
        h=(l-b)//2; c=0
        for x in q(s)[:h]: c=(x+c)//10
        assert d==(b-1 if g else max(0,b-2*(1-c)))
        counts[2 if g else 1-c]+=1
    elif d:
        a=a9(s)
        if l%2==0:
            assert a>=2 and d==a-g
            births[g]+=1
        else:
            assert d==(2 if g else 1)
            births[2]+=1
print(counts,births)
for a in range(2,202,2):
    Q=10**(a+2); x=int('54'+'4'*(a//2)+'5'*(a//2)+'45')
    y=109*Q-10; z=110*(Q-1)
    assert R(x)==y and R(y)==R(z)==209*(Q-1)
    assert all(str(k)!=str(k)[::-1] for k in [x,y,z,R(y)])
    assert B(str(y))==B(str(z))==a-1

def rev(x,h): return int(str(x).zfill(h)[::-1])
for v in range(2,8):
    cases=renew=0
    for left in product(range(19),repeat=v//2):
        if left[0]<10: continue
        V=left+((9,) if v%2 else ())+tuple(18-x for x in left[::-1])
        p=0
        for x in V: p=10*p+x
        D=p-10**v
        assert 0<=D<=10**v-2
        for k in [1,2,3,4,5,6,8,10,12,16,20]:
            t=10**k; h=v+k+1; H=10**h
            X=10**(v+k)+D+1; A=t*(D+1)+1
            b=2*k-1; gain=k
            while b>0 and gain>0:
                xx=X+H-rev(A-1,h); aa=A+H-rev(X-1,h)
                if X==A or xx==aa: renew+=1; break
                if xx>H: h+=1; H*=10; b-=1
                elif aa>H: h+=1; H*=10; b-=2; gain-=1; xx*=10
                X,A=xx,aa
            cases+=1
    print(v,cases,renew)
```

Observed consumption counts [2220,3379,5453] and birth counts [9809,1350,2050]; 100 all-width-family instances pass. Delayed-contact finite diagnostics v=2..7, k in {1,2,3,4,5,6,8,10,12,16,20}: counts [99,99,1881,1881,35739,35739], all zero renewals before stock/rank gain exhausted. Finite diagnostics are NOT the general delayed-contact theorem. No Lean executable in this runtime, and no complete existence proof or claim of formal verification.
