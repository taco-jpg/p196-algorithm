# Odd-rank modular coalescent redistribution (researcher 1135)

Status: parameter-uniform paper proof of a new same-next representative and its immediate physical rank-loss obstruction. No Lychrel existence claim. No Lean compiler or official replay was available in this chat; the accompanying Lean source is an uncompiled arithmetic candidate, not a verified endpoint. Distinct from native #964's iteration of the original three stock levels.

Let p,u >=3 be odd, w>=2 even, Q=10^p, H=Q/10, X=Q^u, T=X/Q, Z=Q^w. Let N be the actual supplied #964 N2 endpoint. The stated odd-p Delta satisfies 11 Delta=39H+16 and 11 L=49H+17 by geometric-series arithmetic (or direct digit multiplication). Hence
    N=(39H+5)X^2 Z+(71H-16)XZ+(49H+17)(X-1).
Define
    M=(38H+2)X^2 Z+(Q^2-3Q+2H-12)XZ
      +(9H+6)X+10T-19H-7.

## Exact physical same-next proof

Put m=2u+w+1. Both integers have exactly mp+1 digits. In base Q, with indices counted from the units block, their nonzero blocks are as follows (unlisted blocks zero; range 2..u-2 can be empty):

index          N                M
m              3                3
m-1            9H+5             8H+2
u+w+1          7                Q-3
u+w            H-16             2H-12
u+1            4                0
u              9H+16            9H+6
u-1            Q-1              9
2..u-2         Q-1              Q-1
1              Q-5              Q-2
0              H-17             H-7

The ranges are disjoint for u>=3,w>=2. Every block is in [0,Q), the first digit is 3 and the last is 3; N's second digit is 9 and its penultimate digit is 8, whereas M's second digit is 8 and penultimate digit 9, so both are nonpalindromes.

Reflection is exactly i -> mp-i, not a padded reflection. The digit changes from N to M occur in reflected antisymmetric pairs:
* at (m-1)p, -3 and at p, +3;
* at mp-1, -1 and at 1, +1;
* at (u+w+1)p+j, +9 for 1<=j<p, and at (u-1)p+(p-j), -9;
* at (u+w)p, +4 and at (u+1)p, -4;
* at (u+w+1)p-1, +1 and at up+1, -1.
Thus the actual decimal addition satisfies F(N)=F(M). There is no arithmetic replacement of the physical orbit by M: M is an alias with the same immediate future, not the physical value N.

For equal true widths, equality of F is equivalent to equality of all reflected pair sums: if two symmetric raw profiles differ, delete their common outer pairs; the outer surviving coefficient is a nonzero multiple of 10 (reduce the polynomial identity mod 10), while all lower coefficients have absolute value <=18 and cannot cancel its leading contribution (sum of geometric series). Contradiction.

## Exact amplification, arbitrary stock count

Let A=Q^2+Q-10. Exact integer identity:
    M=(X-1)[(38H+2)Z(X+1)+(Q^2-3Q+2H-12)Z+9H+6+Q+1]
        +(Z-T)A.
Therefore M mod (X-1) equals (Z-T)A mod (X-1). In fact X-1 divides M iff u divides w+1:
write j=w mod u. The residue of T A equals X-10T+Q (strictly between 0 and X-1). If j<=u-3, Q^j A lies in [0,Q^(u-1)+Q^(u-2)), strictly below that residue. If j=u-2, its residue is T-10Q^(u-2)+1, also strictly below. If j=u-1, Q^j=T, so divisibility holds.

In particular w=ku-1 with k positive odd, and rank r=up (arbitrary multiplicative factor u>=3). There are (k+2)r+1 actual digits. Set a=(38H+2)T+Q-3, b=(2H-12)T, c=9H+6. Then M=a X^(k+1)+b X^k+c X+(10T-19H-7). Because a+b+c+10T-19H-7=4(X-1),
    M=(X-1)[a sum_{i=0}^k X^i+b sum_{i=0}^{k-1} X^i+c+4].
This is a nonuniform exponent-rank gain with independently unbounded block count k, rather than the native N2 divisibility by Q^2-1. It is an exact alias, not a recurrent return.

## Immediate rank-loss obstruction, all actual widths

Using the displayed M blocks, the true reversal is
    R(M)=3+10 sum_{i=0}^{m-1} R_p(M_i) Q^(m-1-i),
where R_p reverses exactly p padded digits. Evaluating the geometric run gives
    W=F(N)=F(M)
     =(78H-89)X^2 Z+(32H+78)XZ+(98H-76)X+H+76.
The four nonoverlapping packets have digit sums 9p-11, 20, 9p-5, 14. Thus s(W)=18(p+1), independent of u,w. Its leading digit is 7 and units digit 6, so W is nonpalindromic. F(W) has width mp+2 and units digit 3. Any same-next representative V of W must have width mp+1: a shorter input cannot reach width mp+2; a width mp+2 input would have a no-overflow addition with leading output 1, which forces leading digit 1, units digit 0 and incoming top carry 0, hence output units 1, impossible. A larger input cannot decrease width.

The same-width raw profile theorem gives s(V)=s(W). Any positive multiple of 10^r-1 has digit sum >=9r: aggregate digits by exponent mod r, repeatedly replace 10 units in one column by 1 in the next cyclic column. Total mass decreases by 9, remains positive, and residue is preserved. At termination all columns <=9, and the nonzero value <=10^r-1 must equal 10^r-1. Hence final mass=9r.
Since 18(p+1)<9up for p,u>=3, no positive V with F(V)=F(W) is divisible by 10^(up)-1 or any 10^r'-1 with r'>=up. The amplified rank is lost at the very next physical clock; naive same-next reembedding cannot iterate it.

## Delayed return constraint

With a=up and J_t the true top exponent after t physical clocks from W, let P=[0,p] union [a,a+p]. W's support is contained in P union (J_0-P). At each step, reflection sends P enlarged by radius t to (J_t-P) enlarged by t, and vice versa. The actual addition has carry at most 1: outside the source-plus-reflection support, an incoming carry can produce a nonzero digit only one position beyond that support. J_{t+1}-J_t is 0 or 1, so induction gives support in P+[-t,t] union (J_t-P)+[-t,t]. Therefore s(F^t(W)) <=36(p+2t+1). For same-width aliases, reaching rank >=up requires 8t >= (u-4)p-4. This lower bound concerns same-width aliases only; longer-width aliases at later clocks are not excluded by it. It excludes uniform bounded-delay rank recovery as u grows, but not a variable-delay renewal.

## Evidence
Independent literal checker: 693 cases p=3,5,...,19; u=3,5,...,15; w=2,4,...,22, checking true widths, ordinary reverse/add equality, nonpalindromicity, exact next W, digit mass, exact divisibility iff, and factored quotient when applicable. Finite check supports but does not prove uniform identities. No infinite safe path or rank-renewal closure established.
