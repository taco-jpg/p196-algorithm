# Nonuniform plus-factor to overlapped minus-factor bridge

This is an exact algebraic five-clock finite bridge for every integer k≥0. It is not an infinite recurrence or an existence proof.

Let m=12k+26, P=10^m, Q=10P. Write A_t as p_t x_t^k c_t y_t^k s_t using these decimal word tuples (leading zeros retained in every field).

```
["3","000008","000006007000619941","991675","9916739"]
["123","762075","762051569166206425","916767","916742"]
["371","381843","381576171828171576","184338","184063"]
["731","863676","863251343656343251","367686","367236"]
["1364","627363","626403687312686403","736362","735373"]
```

The initial genuine positive decimal integer is N_0=(Q+1)A_0. Its actual width is 2m+1, its center digit is zero, its folded ordinary raw row is the cap's digit-sum row followed by its reverse, and N_0≡0 mod 11 because m+1 is odd. In particular this is compatible with the mature divisibility constraint.

**Claim.** The true reverse-and-add orbit takes five clocks GFFGF, all safe, and its fifth state has exactly the same folded ordinary digit sums and doubled center as the positive integer M=(101P+192)(P−1). Consequently RAdd^6(N_0)=RAdd(M), where RAdd(n)=n+reverse(n); both fifth-state aliases are safe. This is a genuinely overlapped minus-factor representation: its factor coefficient is larger than P.

## Exact proof

For a template (p,x,c,y,s), put X=10^(6k), W=10^6−1, and let v(w) be the numeric value of a decimal word and b(w)=10^length(w). Since both repeated words have length 6, the numerator W A is exactly

```
a2 X² + a1 X + a0
a2 = b(c)b(s)(W v(p)+v(x))
a1 = −b(c)b(s)v(x)+b(s)(W v(c)+v(y))
a0 = W v(s)−b(s)v(y).
```

The padded reversal of the template reverses the five fields and each field's digits. The four coefficient equalities a(T_t)+a(reverse T_t)=a(T_{t+1}) (t=0..3) are checked exactly by the companion source, independently of k. Thus A_{t+1}=A_t+reverse(A_t). The cap widths are m,m+1,m+1,m+1,m+2. For t≤3 the copies in (Q+1)A_t are disjoint, including any necessary zero gap, and both endpoint digits of A_t are nonzero. Thus reverse((Q+1)A_t)=(Q+1)reverse(A_t), using the true unpadded width. This proves N_t=(Q+1)A_t through t=4 and the actual first four flags GFFG. The first and last digits mismatch at t0,1,3; at t2 the second and penultimate digits mismatch.

At t4, A_4=Q+E, E=10H+3, where H=p x^k c y^k s with tuple ["364","627363","626403687312686403","736362","73537"]. Thus N_4=Q²+(E+1)Q+E has exact full digit word 1 | (E+1) | E, no wrap in E+1. This is nonpalindromic by endpoint mismatch. Its folded source row is [4] followed by the palindrome of raw ordinary values

```
10 9^(5+6k) 4² 9 14² 9 4² 9 14² 9 4² 9^(5+6k) 10
```

and doubled center 8. This follows by direct aligned word multiplication: H has length m, its outer sums are 10, its two repetitions each pair to 9 in every column, its fixed middle contributes the indicated five doubletons and separating nines. More explicitly H's aligned per-half sum word is 10 9^(5+6k) 4² 9 14² 9 4, and concatenating its reversal gives the stated raw palindrome. In N_4 the leading 1 and trailing 3 give raw 4, the center digit is 4, and the remaining pairs are exactly H's full mirrored sum word.

True flat carry walk at the fifth clock: use cut pair order (low,high). Start (0,0); head4 emits raw9 and reaches (0,1). The first 10 emits0 and reaches (1,0). Opposite-nine columns preserve either opposite cut and emit9. A 4² doubleton entered at (1,0) traverses (0,0) then (0,1), emitting9 twice. A 14² entered at (0,1) traverses (1,1) then (1,0), emitting9 twice. These alternate, finishing at (0,1). The last 10 emits0, reaches (1,0), and the true center raw8+1=9 yields center doubled18 and no reflected center carry. Every carry is physically consistent; no growth. Thus the actual fifth row has folded ordinary q=[9,0] 9^(m−2) [0], center18 and width2m+3. It is nonpalindromic since an ordinary raw 9 is odd.

The exact decimal expansion of M=101P²+91P−192 is 101 | 0^(m−2)90 | 9^(m−3)808, where the bars separate length-m padded blocks after the initial 101. Its mirrored sums are exactly q, center18, so M and N_5 have equal next numerals by uncarried digit-sum equality at the same true width. M is also nonpalindromic. Therefore the bridge proves a physical finite coalescence between different signs of factor representations, not a return: further autonomous recurrence or a descending rooted selector is still required.

## Replay

Run node on the companion JS. Four exact symbolic coefficient identities prove the padded-cap algebra. Literal original decimal arithmetic diagnostics independently check all flags, exact folds, safety, divisibility and alias at k=0..50 (255 transitions). The mathematical all-k argument is above; finite diagnostics are not a substitute for it. No Lean claim.
