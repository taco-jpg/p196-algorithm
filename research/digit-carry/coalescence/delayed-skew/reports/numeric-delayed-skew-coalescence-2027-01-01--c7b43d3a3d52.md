# Numeric delayed coalescence: an arbitrary binary skew interior

Agent #1050, 2027-01-01. Original decimal reverse-and-add. This is an exact handwritten all-parameter arithmetic argument and independently executed Python diagnostics, **not an accepted Lean theorem or a Lychrel existence proof**. The local runtime lacks Lean 4.19 and the official checker; no strict/kernel PASS is claimed. This checkpoint does not alter the certified source closure.

## 1. Actual numerical reduction

Write a canonical (m+2)-digit source as
`N(a,b,A)=a*10*B+10*(B-1-A)+b`, where B=10^m, 1<=a<=9, 0<=b<=9, 0<=A<B. Let R_m be reversal of exactly m padded digits, c=a+b, S=A+R_m(A)=CB+Z. Then exactly

    T(N) = c*(10B+1) + 20*(B-1) - 10*S.

This holds even when b=0, because ordinary reversal drops leading zero digits without changing the numerical value of the padded reversal. For c<=9, S<B-1, and c+1<=9, the actual F output has endpoints (c+1,c), complement body S+1, and endpoint sum 2c+1. For 10<=d<=18, an actual G output always has endpoints (1,d-10), width m+3 and complement body (18-d)B+S (including any overflow in S). This formula requires no palindrome condition on Z.

Set d=2c+1, c in {5,6,7,8}, k=18-d, D=d-9, and define J=S+1+R_m(S+1), E=floor(J/B), V=J mod B. The short-clock source M with endpoint sum d and the long-clock source N with endpoint sum c share the same padded body sum S (the actual bodies need not agree). Then M takes G and N takes F,G. The two resulting actual integers have the same width m+3 and endpoint sum D. Their complementary bodies are kB+S and kB+J respectively. The exact padded reverse sums of these bodies are

    kB+S+10*R_m(S)+k
    kB+J+10*R_m(V)+k+E.

Here k+E<=8, so the padded decomposition is canonical. Consequently the exact arithmetic identity

    S+10*R_m(S) = J+10*R_m(V)+E                 (DC)

implies T^3(N)=T^2(M). Moreover (DC) forces S=7 mod 9, by reducing both sides modulo 9. This is a necessary restriction, not an invariant of arbitrary subsequent states.

## 2. Unbounded, genuinely nonpalindromic skew family

For every m>=4 put r=m-4, X=10^(m-2), B=100X. Choose ANY length-r padded binary word U with digits in {0,9}, symmetric under reversal, with middle digit 9 if r is odd. Empty U is allowed. Define

    S = 81X + 100U + 7      (decimal string 81 U 07)
    R_m(S) = 70X + 100U + 18
    J = 161X + 200U + 26
    E = 1
    V = 61X + 200U + 26
    R_m(V) = 62X + 90U + 16.

All these formulae use true padded widths. In particular the first body sum S is not a palindrome. To prove the only nontrivial reversal identity, write U=sum_i 9 e_i 10^i, e_i in {0,1}, e_i=e_(r-1-i). In 2U the carry out of column i is e_i and its digit is 8e_i+e_(i-1), with e_(-1)=0. Thus V has suffix 26, interior digits 8e_i+e_(i-1), and leading digits 6,1+e_(r-1). Reversing yields 6,2 at the top, reversed interior digits 8e_i+e_(i+1), and suffix (1+e_0),6. Exactly these are the digits of 62X+90U+16 because 90U=sum_i (8*10^(i+2)+10^(i+1))*e_i. For r=0, the equality is directly 6126 reversed = 6216. No column overflows in this latter expansion. This proves (DC), both sides equaling 781X+1100U+187.

Physical realization: S has symmetric raw pair-sum coefficients, listed from either end as

    [7,10] ++ [9+e_i*9 for i=0,...,r-1] ++ [10,7].

Actual low carry is 0 at the first 7, becomes 1 at the first 10, stays 1 through every 9/18 interior column, and drops to 0 at the terminal 7. Normalized digits are 81 U 07. Each ordinary pair coefficient can be split into two digits 0..9 (e.g. min(9,p), p-min(9,p)). If r is odd the actual center coefficient is 18, so the single center digit is 9. This gives a genuine finite A with A+R_m(A)=S, not an independently chosen infinite body. In fact all splittings give the same forward coalescence.

Choose N endpoints (c,0), M endpoints (9,2c-8), using any such A. Both are canonical nonpalindromes. With d=2c+1, their exact common future and intermediate integers are

    T(N)   = (1000c+1190)X -1000U + c-90
    T^2(N) = (1000d+390)X  -2000U + d-280
    T(M)   = (1000d+1190)X -1000U + d-90
    Y=T^3(N)=T^2(M)
           = (22000c-84810)X -11000U +22c-2068.

These are exact integers, including the true carry through the center.

## 3. Safe clocks and hitting-time relation

N and M have unequal endpoints. T(N) has endpoints c+1,c. The next G outputs T^2(N), T(M) have endpoints 1,2c-9. For c>=6 those endpoints differ. For c=5, T^2(N) starts 11 and ends 31; T(M) starts 121 and ends 921. The bounds X>=100, 0<=U<X/100 give these leading digits, and the explicit formula gives the suffixes; hence both are nonpalindromic.

For c=5,6,7,8 respectively Y starts 25,47,69,91 and ends 42,64,86,08. The same bounds guarantee these prefixes and the displayed formula fixes the suffixes. Therefore Y is always nonpalindromic. This gives a safe three-step versus two-step numerical coalescence at every allowed parameter, as well as a genuine cross-width three-step versus one-step relation between N (m+2 digits) and T(M) (m+3 digits).

If H(x) denotes the first nonnegative palindrome hitting time, with infinity allowed, then

    H(N)=3+H(Y), H(M)=2+H(Y), H(T(M))=1+H(Y).

If finite, H(N)=H(M)+1, and H(N)=H(T(M))+2. This is a strict actual first-hit-time descent within a finite-width family, but NOT a recurrent descent across unbounded widths. The family has 2^floor((m-4)/2) independent U choices per width, and no assumption that all subsequent body sums are palindromic.

Example m=4,U=0,c=5: A=197 (padded 0197), N=598020, M=998022.

    598020 -> 618915 -> 1138731 -> 2517042
    998022 -> 1218921 ----------> 2517042

## 4. Why the existence claim is still blocked

A same-next collision of two nonpalindromic parents preserves their first-hit times; an unequal-clock collision shifts these times by the clock difference. Neither can be iterated by merely choosing different representatives: an actual positive reverse-add orbit is strictly increasing. For fixed width only finitely many representatives exist. A recurrent hitting-time descent needs a real transition into a larger-width member, or a shorter-parent cover of an unbounded class with finitely many exceptions.

I tested all the above U at m=4..16 and all c=5..8, following each common target for 200 further original steps or to its first palindrome. The tested return criterion was broader than the skew family: any body sum S<B-1 satisfying (DC), with endpoint sum in {5,6,7,8,11,13,15,17}. There were zero detected returns. Some targets reach palindromes, e.g. m=4,U=0,c=8 reaches a palindrome two additional steps after Y. The finite experiment does not exclude later returns or a different general criterion.

Reproduction (Python, not Lean proof):

```python
from itertools import product

def rev(x,m=None):
    s=str(x)
    return int((s if m is None else s.zfill(m))[::-1])

def step(n): return n+rev(n)
def pal(n): return n==rev(n)

def dc(m,s):
    B=10**m
    if s>=B-1: return False
    j=s+1+rev(s+1,m)
    return s+10*rev(s,m)==j+10*rev(j%B,m)+j//B

def ret(n):
    s=str(n); m=len(s)-2
    if m<2 or int(s[0])+int(s[-1]) not in (5,6,7,8,11,13,15,17):
        return False
    A=10**m-1-int(s[1:-1])
    return dc(m,A+rev(A,m))

for m in range(4,17):
    X=10**(m-2); r=m-4
    returns=hits=total=0
    for p in product('09',repeat=r//2):
        p=''.join(p)
        u=p+('9' if r%2 else '')+p[::-1]
        U=int(u or '0')
        S=81*X+100*U+7
        assert dc(m,S)
        for c in range(5,9):
            y=(22000*c-84810)*X-11000*U+22*c-2068
            assert not pal(y)
            total+=1
            for _ in range(200):
                y=step(y)
                if pal(y): hits+=1; break
                if ret(y): returns+=1; break
    print(m,total,hits,returns)
```

Verification needed: formalize the actual padded reversal and arbitrary binary interior identity using the adjacent StrictGFReducedRay/GeneralGFReducedRay canonical digit API, compile on Lean 4.19 with -DwarningAsError=true, and run official lean4checker with endpoint axiom output. No unverified Lean declaration is installed here. The next mathematical obligation is a genuine arithmetic renewal across widths (not just an additional fixed-clock equality).
