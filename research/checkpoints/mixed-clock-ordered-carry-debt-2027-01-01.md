# Mixed-clock ordered carry debt and mandatory equal-endpoint returns

2027-01-01. Independent whole-number arithmetic checkpoint. **Mathematical derivation, not a Lean/kernel-verified theorem or existence certificate.** No new branch or PR. Upstream exact source blobs retrieved: VariableClockComplement d881c4abfd3ffc274702d77632780b0b9d35ebfe; GeneralGFReducedRay 16080204f76c022bdbcb94081db0432a74fa2e68; prior pal-normalized-Z obstruction df4e0e2bccef75b3a368f14dfbdf6c7db61beb30. This note makes NO assumption of palindromic/antipalindromic normalized bodies or a chosen clock.

## 1. Exact position-weighted reduction for both kinds of carry

Let m>=1, B=10^m, 0<=A<B, R=rev_m (padded), W=A+R(A), c=a+b with 1<=a<=9, 0<=b<=9. The physical numeral is n=10aB+10(B-1-A)+b. Write its symmetric complementary raw coefficients q_i=A_i+A_(m-1-i), 0<=i<m. For eta in {0,1}, put k_0=0 and
  k_(i+1)=floor((q_i+k_i+eta*[i=0])/10).
Let e_eta=k_m=floor((W+eta)/B), Z_eta=W+eta-e_eta B, K_eta=sum_(j=1)^m k_j 10^(m-j), and D_eta=W-9K_eta. All carries are bits, including eta=1 because the external unit increment occurs only at i=0 where k_0=0.

The coefficient of 10^i in D_eta is q_i-9k_(m-i), which is in [0,9]: at the reflected column, outgoing 1 requires q_i>=9 and outgoing 0 requires q_i<=9. Thus 0<=D_eta<B. Opposite digits are equal or the oriented pair 0/9 or 9/0. This includes the genuine odd center and requires no reconstruction assumption.

Reversing the normalized digit equation z_i=q_i+k_i+eta*[i=0]-10k_(i+1), then summing with powers of 10, gives
  R(Z_eta)=W+eta B/10+floor(K_eta/10)-10K_eta.
Since K_eta=10floor(K_eta/10)+e_eta,
  10 R(Z_eta)=11D_eta-W+eta B-e_eta.                (1)

If t is the trailing-nine length of Z_0, the increment changes just the first t outgoing carries from 0 to 1. Indeed this occurs exactly when the corresponding initial raw coefficients are all 9; it stops at the first non-nine. Therefore
  D_1=D_0-B+10^(m-t).                             (2)
This includes t=0 and the all-nine case t=m.

## 2. Exact all-clock scalar recurrence and growth-to-growth reset

The upstream physical recurrence has precisely the following integer formulas:
  ordinary G (c>=10): k=18-c, A'=kB+W, B'=10B, c'=c-9;
  G9 (c=9 and e_1=0): A'=9B+W+1, B'=10B, c'=10;
  F (otherwise): A'=Z_1, B'=B, c'=2c+1-e_1.

By (1), with W'=A'+rev_(m')(A'), the full mixed-clock equations are
  ordinary G: W'=k(B+1)+11D_0;
  G9:         W'=10(B+1)+11D_1;
  F:          10W'=9W+11D_1+B+10-e_1(10B+1).    (3)
The first formula agrees with upstream Hsum. The third formula treats a flat clock with genuine carry selection, including the all-nine residue. There are at most four F clocks between growth clocks, because c' >= 2c on F and c>=10 forces growth. Thus every growth output resets W to a single affine function of the relevant reduced ray. A growth-to-growth mixed map can compute the at-most-four subsequent F steps with (3) and then extract the next D from the physical W.

To extract carry data from W alone without arbitrary raw words: the outer raw coefficient p=q_0 is the unique integer in [0,18] congruent to W mod 10 with p <= W/10^(m-1) < p+2. For m>=2, subtract p(1+10^(m-1)) and divide by 10 to recurse at width m-2; at m=1 the center is W and must be even. Physical raw coefficients are uniquely recovered. Conversely symmetric coefficients in [0,18] with even true odd center are realizable by splitting each pair q into min(q,9) and q-min(q,9). This is a scalar arithmetic compiler for evaluating the resource, not an all-time safety claim.

## 3. Exact Bad debt

Only two transition types can output palindromes: F with e_1=1, or ordinary G with c=11. All other output endpoint pairs differ. Let U_m=(B-1)/9, and J=U_m-K_1 >=0. At F with e_1=1, equation (1) gives
  D_1-Z_1=B-1-9K_1=9J,
  10(R(Z_1)-Z_1)=99J.
Thus the next numeral is a palindrome iff J=0, i.e. EVERY plus-one normalization carry is 1. Equivalently q_i>=9 for every i: this follows from the carry recursion with k_0=0 and the extra unit only at i=0. Every safe equal-endpoint flat output has strictly A'<rev(A'), with a positive position-weighted discrepancy. This is not merely a head criterion.

For ordinary G at c=11, k=7, the exact signed output-body difference is
  rev_(m+1)(A')-A'=W'-2A'=9W-99K_0-7(B-1).
Its zero is exactly the remaining Bad case. These two equations are necessary and sufficient for one-step Bad, with true width and center.

Positive order alone is insufficient to propagate safety: n=104930 has m=4, A=9506, c=1, W=15565. The first F with e_1=1 gives n'=144331, A'=5566<6655, safe. The next F with e_1=1 gives 277772, a palindrome (all plus-one carries are 1).

## 4. Global theorem: any genuinely mixed infinite orbit needs infinitely many equal-endpoint flat returns

Assume an actual orbit has only finitely many F with e_1=1. From some time onward every F has e_1=0. There is then an exact deterministic head graph:
  c<=8 -> 2c+1; c=9 -> 10 (G9); c>=10 -> c-9.
Its cycles, with transients 12->3,14->5,16->7,18->9, are
  (1,3,7,15,6,13,4,9,10),
  (2,5,11),
  (8,17).

Let p=A_0+A_(m-1). At F with e_1=0, p<=9 since W+1<B. The new body's leading digit is at least p and its unit is (p+1) mod 10. Hence p<=8 implies p'>=2p+1, whereas p=9 implies p'=9. At ordinary G, p'=(18-c)+e_0+(p mod 10). In particular p>=10 implies e_0=1. At G9, p'=9+((p+1) mod 10).

Exclude the nine-cycle: start at c=9, so p<=9. G9 followed by G10 produces p''=9+p if p<=8, and p''>=17 if p=9. The required F with c=1, e_1=0 forces p=0 at G9 and p''=9. The three flats c=1,3,7 preserve p=9. The G at c=15 then gives p'>=12, so the required F at c=6 necessarily has e_1=1, contradiction.

Exclude the three-cycle: G at c=11 gives p'>=7. The F at c=2 with e_1=0 requires p'<=9. If p'=7 or 8, the next F at c=5 has p''>=15, forcing e_1=1. Otherwise p'=9, preserved by the two F at c=2 and 5. The next G at c=11 gives p'>=16, again forcing e_1=1 at c=2.

Only the strict GF head cycle (17,8) remains. Therefore any infinite orbit not eventually strict GF must have infinitely many F with e_1=1. This holds even for orbits containing palindromes; it is a clock obstruction, not an existence proof. In particular a genuinely mixed safe tail cannot rely forever on unequal output endpoints.

## 5. Dense obstruction to a width-independent normalized-W-only safe cone

For any flat head c in 1..9, every actual raw coefficient word q_i=9+p_i with symmetric decimal digits p_i is an immediate Bad source: W=B-1+P with P padded palindromic, e_1=1, and A'=P. At every even m, every padded palindrome P is realizable by splitting each q_i between two digits, no center issue. Take the actual endpoints a=c,b=0; the input is itself nonpalindromic, while the output has equal endpoints c,c and palindromic complementary body.

As m=2r tends to infinity, P/B is dense in [0,1] (the leading r digits of P are arbitrary and the rest are their reflection, with error <10^(-r)). Hence immediate Bad sources have normalized W/B dense in [1,2] at arbitrarily large widths. A universal no-Bad cone that accepts every physical state with c fixed and W/B in a fixed open interval meeting (1,2) cannot be correct. For width-uniform open-interval cones, the FE1 boundary W=B-1 is also immediate Bad, since A'=0; no W=B physical state for m>=2 (p congruent 0 mod10 must be 0 or 10; p=0 gives W<B/5, p=10 gives W>=B+10). Together with section 4, this rules out a genuinely mixed forward-safe class specified solely by such open normalized-W intervals. It does NOT rule out discrete arithmetic sublanguages, width-dependent thin cones, carry-conditioned cones, or bounded-Bad ranked strata.

## 6. Verification and remaining target

Independent exact Python diagnostics checked the original numerical reverse-and-add, the reconstructed physical next numeral, both D bounds, equations (1)-(3), the increment carry-run identity, endpoint-pair formulas used in section 4, and the flat Bad equivalence. Exhaustive: every A at m=1,2,3,4 and every c=1..18, 199980 physical transitions. Additional: 2000 seeded random bodies with widths 5..200 and all c, 36000 transitions. All passed. These are diagnostics only; the global arguments above are mathematical derivations, not extrapolations from the sample.

Lean4.19.0 and official lean4checker are not available in this chat runtime; no new strict compile, official replay, or axiom audit was performed. Upstream source retrieval is not a claim of independent rechecking upstream receipts. No sorry/admit/native_decide proof is offered. No finite seed or all-time invariant established.

The next concrete arithmetic obligation is to construct a nonempty physical growth-to-growth class for (3) whose carry debt J is nonzero at every required FE1 return, and whose signed G11 debt is nonzero, or a genuine decreasing finite Bad budget. Section 4 proves the FE1 debt cannot be bypassed by indefinitely choosing unequal endpoints on a genuinely mixed orbit. Section 5 proves a normalized-W interval without positional information is insufficient. A position-aware carry-conditioned thin class is needed.