# Antisymmetric overlap: exact rebasing obstruction and arbitrary-rank coalescence (2027-01-01)

**Status:** paper proof of two finite-transition theorems and a general exact block update. Not an all-time existence proof; no Lean kernel verification claimed. Uses the original `Lychrel196.step` / `reverse10` semantics in `lean/P196/Foundations/LychrelDigitSums.lean`. No new branches, axioms, or alternative dynamics.

Write Q=10^k, R_j for reversal padded to exactly j input digits (the output is an integer), and R for ordinary reversal. A positive antisymmetric overlap is
`E = sum_i a_i 10^i` with a_i in [-9,9], a_i=-a_(k-1-i), 0<E<Q. It is exactly a positive difference D-R_k(D) for some k-digit D: choose each reflected digit pair with the prescribed difference; the highest nonzero positive coefficient can be realized by a positive high digit. If leading coefficients vanish, choose equal positive outer digits. This claim does not require D to have the extra mod-9 condition of a protected precursor. Set N=(Q+E+1)(Q-1).

## 1. Global exact block update and rebasing

For any actual positive integer n=A Q+B, A>0, 0<=B<Q, let L be the actual decimal length of A. Then
```
R(n) = R_k(B) * 10^L + R_L(A).
n' = A Q + B + R_k(B)*10^L + R_L(A).
```
This follows by concatenating actual digits of A with exactly k padded digits of B; it does not assume a carry-free center. If L>=k, put h=L-k and T=B+R_L(A). The new normalized pair is
```
A' = A + 10^h R_k(B) + floor(T/Q)
B' = T mod Q.
```
For L<k use the first whole-integer expression and Euclidean division. At a prospective growth g>0 the normalized pair at Q*=10^g Q is
```
A* = floor(A'/10^g)
B* = (A' mod 10^g) Q + B'.
```
It represents a protected disjoint factor exactly when A*<Q* and A*+B*=Q*-1. No choice of a factor asserts a transition; these are equalities to test on the actual integer. When A*+B*=Q*-1, its cap is A*+1. For A*=D>0, D<Q*, ordinary reversal of (D+1)(Q*-1) is (10^len(D)-R(D))(Q*-1), so the next D is D+10^len(D)-R(D); after a disjoint step D'=1 mod 9. A palindrome there would require D'+R(D')=10^len(D')-1, impossible modulo 9. At D*=0 the factor is a repdigit palindrome and must be rejected.

For the first overlap row E>0, its exact digit decomposition is high block 1 followed by padded k-digit E-1, then padded k-digit Q-1-E. Thus with Z=R_k(E) and t=v_10(E),
```
R_k(E-1)-Z = Q-11*10^(k-t-1)
step(N) = (Q-1)(11Q+E-10Z) + 11(Q-10^(k-t)).
```
The first identity subtracts one from the first nonzero low digit and turns precisely t lower zeros to nines. It covers t=0 (debt zero) and t>0. This is the true normalized decimal integer, not a formal reversal of signed coefficients.

More generally for C=H Q+e+1 with H=1..9, e>=H, 0<=e<Q, let M=C(Q-1). With Z_e=R_k(e), if e mod 10>=H,
```
step(M) = (Q-1)(C+10(Q-Z_e)-H).
```
If e mod 10<H and j>=1 is the first nonzero digit position of e above the units (necessarily exists), the same quotient expression has added debt 11(Q-10^(k-j)). This is because subtracting H crosses exactly j positions; equivalently R_k(e-H)-R_k(e)=-H*Q/10+11*(Q/10-10^(k-j-1)). This handles k>=2 and the stated H,e bounds. No claim is made for H outside this range by this formula; the general block formula above always applies.

## 2. One-clock obstruction, all antisymmetric coefficients

**Theorem.** For k>=4 and every positive antisymmetric overlap E, 10Q-1 does not divide step(N). This does not require a bounded support, fixed gap, fixed digit alphabet, or bounded coefficient rank. (Small exception k=3, E=495 gives step(N)=555(10Q-1).)

Proof. Put C=11Q+E-10Z, B=11(Q-10^(k-t)), so step(N)=(Q-1)C+B.

Case t=0. The debt vanishes and gcd(Q-1,10Q-1)=9. If the new factor divides, C=m(10Q-1)/9 for a positive integer m. Since 0<E,Z<Q, C<12Q, hence m<=10 for k>=4. Let e=E mod 10 (1..9). The last digit of C is e and (10Q-1)/9 is a repunit, so m=e. Because eQ/10<=Z<(e+1)Q/10, we have 10-e<C/Q<12-e. Substituting C=e(10Q-1)/9 forces e=5. Write E=10V+5, P=Q/10. Substitution now forces
```
R_(k-1)(V)-V = (4P+5)/9.
```
The RHS is the (k-1)-digit word 44...45.

Here is an exact obstruction to such a signed difference for width m=k-1>=3. Any difference of two reflected m-digit strings has raw antisymmetric coefficients a_i in [-9,9], low to high, with normalizing borrow bits p_i in {0,1}, p_0=p_m=0:
```
a_i = d_i - 10 p_(i+1) + p_i.
d_i+d_j = 10(p_(i+1)+p_(j+1)) - (p_i+p_j), j=m-1-i.
```
These follow from ordinary signed normalization: a_i-p_i=d_i-10p_(i+1), with no outward debt for a nonnegative m-digit result. At the outside pair (5,4), both inner borrow bits must equal 1. If m=3, the raw center coefficient zero demands center digit 9, not 4. If m>=4 the next (4,4) pair forces the new inward low borrow 0 and high borrow 1. At m=4 they must be the same boundary bit, impossible; at m=5 the center digit would have to be 10, impossible. At m>=6 the next (4,4) pair demands 10p_next-p_other=-2, impossible. Thus no t=0 return.

Case t>=1. The signed antisymmetric outer t coefficients vanish: the first nonzero coefficient in low-to-high order determines the valuation because its magnitude is 1..9; reflection then forces the high t zeros. Hence 0<E,Z<Q/10^t and both are multiples of 10^t. The rebase equality implies an integer m such that
```
9 C_new = m(Q-1)+11(1-10^(k-t))
C = 10 C_new + m-11
9 C = m(10Q-1)+11-110 Q/10^t.
```
Indeed reduce step(N)=(10Q-1)C_new modulo Q-1, and substitute back. Now (11-10/10^t)Q<C<(11+1/10^t)Q, so the last equality yields 9<m<12. Its middle equality modulo 10 gives m=1 mod 10, since C ends 0. Therefore m=11, C=(110/9)(Q-Q/10^t). If t=1 this says E=10Z, contradicting v_10(E)=t and 10^t|Z. If t>=2 it gives C>=12.1Q, contradicting C<11.01Q. QED.

## 3. Arbitrary-rank exact two-clock coalescence

**Theorem.** Choose any even number 2r>=2 of exponents p_1>...>p_(2r), with p_1=k-1, p_(2r)=0, reflected p_i+p_(2r+1-i)=k-1, and consecutive gaps >=2. Let
```
S = sum_(i=1..2r) (-1)^(i-1) 10^p_i
E = 5 S
N = (Q+E+1)(Q-1).
```
Then all three actual rows N, step(N), step(step(N)) are nonpalindromes and
```
step(N) = 11(Q-E)(Q-1)
step(step(N)) = (11Q/10)(10Q-1).
```
This allows an unbounded number of signed packets and completely arbitrary reflected gap lengths; the payload disappears at the coalescence. The protected target cap is 11Q/10 at factor width k+1. Not an all-time return: the next overlap need not belong to this family.

Proof. Each pair of consecutive signs +,- contributes 5(10^p-10^q), whose normalized block is 4, then p-q-1 nines, then 5. These intervals do not overlap. Gaps between blocks are zeros. Reflection of exponent gaps therefore reverses the word by just swapping the two endpoints 4 and 5 of each block. In particular R_k(E)-E=S, so Z=6S=6E/5. Since E ends 5, the zero-debt first overlap formula gives step(N)=(Q-1)11(Q-E).

The alternating sum satisfies .099Q<=S<.1Q; thus .495Q<=E<.5Q. The quotient of the first row is C_1=11(Q-E)=5Q+e+1, with 0<=e<Q and e ends 4. Set
```
U=(6Q-11E-5)/10
W=Q/10-1-U=(11E-5Q-5)/10
e=10U+4.
```
We prove W, hence U, is a padded (k-1)-digit palindrome. Expanding W,
```
W=5*10^(k-2) + sum_(i=2..2r-1) 55*(-1)^(i-1)*10^(p_i-1) - 6.
```
Its raw coefficients are +5 at the top, -6 at the units, and nonoverlapping same-sign doubletons (+5,+5) or (-5,-5) in between. All other coefficients are zero. Normalize from the units: -6 gives 4 with borrow 1, a negative doubleton emits 45 in high-to-low order (low -5 with no borrow emits 5 and high -5 with borrow emits 4); a positive doubleton emits 54 (low +5 with borrow emits 4 and high +5 emits 5). Zeros in a borrowed gap are nines; in a nonborrowed gap they stay zeros. The top +5 receives borrow 1, emitting 4. Reflection sends each internal doubleton to the opposite sign and reverses its two positions in the width k-1 word, and matches the intervening gaps (the signs on either side are exchanged and reversed, preserving gap borrow). Thus the normalized digits reflect exactly, including the actual center. W starts and ends 4; U starts and ends 5, so e tens digit is 5.

In the second step the actual high digit H=5 must be subtracted from e ending 4, borrowing exactly across one place. The one-digit-H formula above gives
```
R_k(e)=4Q/10+U
C_2 = C_1+10(Q-R_k(e))-5 = 11Q
step(step(N)) = 11Q(Q-1)+11(Q-Q/10)
              = (11Q/10)(10Q-1).
```
All rows safe: N begins 1 and ends 4; final row is positive with units 0. The middle row is divisible by Q-1, while the final row is not (otherwise Q-1 divides 99Q/10, impossible since gcd(Q-1,10)=1 and k>=3). If the middle were a palindrome its next row would be twice itself, contradicting this divisibility. QED.

Example k=7, exponents [6,4,2,0], E=4950495, corresponding to signed digits [5,0,-5,0,5,0,-5]. This is a genuinely multi-packet instance, with arbitrary-rank extension, rather than a check at increasing padding for one fixed sample.

## 4. Inverse signed-coefficient lift

For an arbitrary proposed positive overlap integer E with k padded digits d, the borrow equations in section 2 give a deterministic outside-in lift to antisymmetric signed coefficients: given p_i and p_(j+1), solve
```
10 p_(i+1)-p_j = d_i+d_j-10p_(j+1)+p_i.
```
The right side must be one of {-1,0,9,10}, with a unique bit pair. Recover the signed coefficients and check [-9,9]. At an even center the two meeting borrow bits must be equal. At an odd center the raw coefficient must be zero, so d_center=10p_right-p_left. These are necessary and sufficient by telescoping normalization and antisymmetry, and produce an actual digit-difference witness. Combined with the normalized block update in section 1 this gives a general exact forward/backward test for variable-length coefficient states. It does not establish an invariant or an infinite backward path with a bounded finite root.

## 5. Independent exact integer regression (not the proof)

Python 3, ordinary integer reversal, tested 108 arbitrary-rank packet instances for k=3..18; all two-clock identities and three safety checks passed. Exhaustive signed coefficient enumeration k=2..8 checked 72,396 positive vectors; the only one-clock rebase was (3,495,555). Reproduce:
```python
from itertools import product
R=lambda n:int(str(n)[::-1])
count=0
hits=[]
for k in range(2,9):
    Q=10**k
    for a in product(range(-9,10),repeat=k//2):
        E=sum(c*(10**(k-1-i)-10**i) for i,c in enumerate(a))
        if E<=0: continue
        n=(Q+E+1)*(Q-1)
        q,r=divmod(n+R(n),10*Q-1)
        if r==0: hits.append((k,E,q))
        count+=1
assert count==72396 and hits==[(3,495,555)]
count=0
for k in range(3,19):
    Q=10**k
    for v in product((-1,0,1),repeat=k//2-1):
        c=[1,*v]+([0] if k%2 else [])+[-x for x in [1,*v][::-1]]
        nz=[(i,x) for i,x in enumerate(c) if x]
        if any(j-i<2 or x==y for (i,x),(j,y) in zip(nz,nz[1:])): continue
        E=sum(5*x*10**(k-1-i) for i,x in enumerate(c))
        n=(Q+E+1)*(Q-1); n1=n+R(n); n2=n1+R(n1)
        assert 5*R(E)==6*E
        assert n1==11*(Q-E)*(Q-1) and n2==11*(Q//10)*(10*Q-1)
        assert all(z!=R(z) for z in (n,n1,n2))
        count+=1
assert count==108
```

**Remaining existence obligation:** establish a genuinely recurrent family of protected factors and antisymmetric overlaps with actual autonomous growth. The coalescence above removes arbitrary signed packet payload and funnels to one cap; it does not regenerate that payload. The one-clock theorem excludes a direct factor-width increment even with unbounded coefficient support, but allows multi-clock returns and larger jumps. No assertion about the infinite orbit of any seed is justified. Lean 4.19.0 formalization and independent kernel check remain outstanding; no unchecked Lean theorem is supplied.
