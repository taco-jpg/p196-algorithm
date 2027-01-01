# Residue 99: signed two-stock quotient and exact obstructions
2026-12-31; independent analytical checkpoint. Not a Lychrel existence proof. No Lean kernel verification claimed.

Use the original decimal reverse-and-add, n=99m, actual width L>=2, W=L-2. Write m=e*10^W+sum_{i=0}^{W-1} m_i*10^i with e in {0,1}, m_{-2}=m_{-1}=0, m_W=e,m_{W+1}=0. In the subtraction 100m-m, beta_0=0 and beta_{i+1}=[m_i+beta_i>m_{i-2}]. Because the product has exactly L digits, the coefficient at position L is e-beta_L=0. Define R=sum_{i=0}^{W-1}m_i*10^(W-1-i) and B=sum_{i=1}^{L-1}beta_i*10^(L-1-i). Reversing the subtraction identity gives rev_L(99m)=99(B-R)+10(beta_L-e)=99(B-R). Hence m'=m-R+B, and 99m is palindrome iff m+R=B. All analysis below is over actual widths, including growth.

## Exact palindrome obstruction
For i=0,...,W-1 write s_i=m_i+m_{W-1-i}, let b_i be the i-th LSD-first binary digit of B, and let A_i be the ordinary carry in m+R, A_0=0. If m+R=B, then
s_i+A_i=b_i+10 A_{i+1}.
Consequently s_i belongs to {0,1,9,10,11}. In particular a digit-pair sum in 2..8 or 12..18 excludes a palindrome. Any s_i=11 requires A_i=0,A_{i+1}=1, while s_i=10 always produces carry 1. Therefore two successive sums 11, or a sum 10 immediately followed in LSD-to-MSD order by 11, exclude a palindrome. Comparing mirrored equations, 10(A_{i+1}-A_{W-i})=(A_i-A_{W-1-i})-(b_i-b_{W-1-i}), whose right side has magnitude at most 2. Thus the outgoing addition-carry word is symmetric: A_{i+1}=A_{W-i}, and b_i-b_{W-1-i}=A_i-A_{W-1-i}. Odd W forces the central quotient digit to be 0 or 5 in any palindrome. These conditions do not assume e=0.

## Two equal-length stocks
Let k>=2, X=10^k, U=(X-1)/9, and m=U(aX+b), 1<=a<=9, 0<=b<=9. These are physical decimal digits a^k b^k. Since 99UX=11(X-1)X and 99*9U(X+1)=99(X^2-1), 10 X^2 <=99m<100 X^2 (X>=100), so L=2k+2 and W=2k. Set u=[b>0], h=[a>b or (a=b and u=1)]. The lag-two borrow bits are beta_1,...,beta_k=u, beta_{k+1},...,beta_{2k}=h, beta_{2k+1}=0. This follows by comparing the first two digits in each stock against the preceding stock, then propagating equal-digit borrows, finally comparing implicit 0 to positive a. Thus B=10U(uX+h), R=U(bX+a), and
m'=U((a-b+10u)X+b-a+10h).
The pal condition is (a+b)(X+1)=10(uX+h).

If 0<a<b, the first iterate is ((10-d)^k d^k) for d=b-a in 1..8, hence enters stock sum 10. For stock sum 10 with a<5, a maps to 2a and b to 10-2a, remaining within true width. For a>=5 the seed itself is palindrome. Hence all ascending seeds reach a palindrome within 3 clocks. If b=0, the first iterate is a^k(10-a)^k, so palindrome within 4 clocks. For a=b>0 the first iterate is 1^(2k)0 (unless already palindrome at a=5); this is a separate binary-stock branch, not asserted to terminate. For descending a>b>0, the seed is palindrome iff a+b=10. Excluding this leaves d=a-b in 1..7; d=8 is only (9,1), already palindrome.

## Exact two clocks in descending nonpal branch
For d=1..7,
m1=X^2+((d+1)U-1)X+(10-d)U,
with actual digits 1 (d+1)^(k-1) d (10-d)^k, and actual W1=2k+1: m1 has 2k+1 quotient digits, leading 1 and second >=2, so 100 X^2<=99m1<1000 X^2. This is genuine width growth. If k>=3, the paired sums contain consecutive 11 from the two interior stocks, proving nonpal. If k=2, the odd quotient center is d; d!=5 excludes pal immediately, and d=5 gives outer pair sum 6, also excludes pal.

For k>=3, let v=[d>=5]. The LSD-first lag-two subtraction compares the (10-d)^k stock first, then d and d+1 against 10-d, then d+1 against d, then equal stock entries, then the leading 1 and implicit 0 against d+1. This gives reversed borrow word 1^k v^2 1^(k-2) 00 and
B1=100UX+11v X+U-11.
The reversal of the actual low W1 quotient digits is
R1=10(10-d)UX+dX+(d+1)(U-1)+1.
Therefore
m2=(11d+10)UX+(11v-d)X+(10-2d)U+d-11.
The exact digit normalizations are:
- 1<=d<=4: (d+1) (2d+1)^(k-1) 0 (10-2d)^(k-2) (9-2d) (9-d).
- 5<=d<=7: (d+2) (2d-8)^(k-1) 0 (19-2d)^(k-1) (9-d).
Here all displayed parenthesized numbers are single decimal digits, and powers mean repetitions. Both have 2k+1 digits, leading >=2 and <=9, so W2=2k+1 exactly (no growth). For d<=4, the LSD-to-MSD mirrored sums begin 10,10,11 since k>=3. For d>=5, they begin 11,11. The palindrome obstruction proves m2 is nonpal in both cases. This gives exact two intermediate clocks, not an inductive renewal. Longer-time perturbations can consume the constant stocks; no replenishment theorem is established.

## Fixed-borrow symmetric perturbation rigidity
For two physical quotients m and mtilde with identical W,e,B, set D_i=m_i-m_{W-1-i}, and similarly Dtilde. Their next quotients are equal iff D_i=Dtilde_i for all i. To prove the nontrivial direction, C_i=D_i-Dtilde_i is antisymmetric, |C_i|<=18, and sum C_i*10^i=0. If C is nonzero, its first nonzero coefficient C_r is divisible by 10 after dividing by 10^r and reducing modulo 10, hence |C_r|>=10. The last nonzero coefficient C_{W-1-r}=-C_r has magnitude >=10, but every lower coefficient has magnitude <=18 and their total contribution is less than 2*10^(W-1-r). Contradiction.

Thus a symmetric perturbation h_i=h_{W-1-i} that preserves actual width, top e, and the physical borrow word is erased by one true clock. Exact conditions for preserving the borrow word (with unchanged implicit digits) are 0<=m_i+h_i<=9 and, at each lag-two comparison, m_i+h_i-(m_{i-2}+h_{i-2}) >=1-beta_i when beta_{i+1}=1, and <=-beta_i when beta_{i+1}=0. These conditions follow from the defining strict comparison, not from a guessed sign pattern. This rules out using only symmetric perturbation degrees of freedom as a renewable forward resource within a fixed borrow fiber.

## Open obstruction / next direction
A candidate would need descending-stock renewal, or changing antisymmetric differences and/or borrow words at the caps, not simply a growing symmetric perturbation. The explicit two clocks establish genuine nonpal states but give no all-time closure and no finite Lychrel seed. No new Lean claim is made.