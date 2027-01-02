# Run 21 — odd-stock extension crosses the folded center, but reflected bulk drift forbids a growing inverse

2027-01-02. Recovered current main README/check.py and Run20/17/19. Issue506 remains open; latest inspected Root anchor 8308936759 explicitly describes source-only inverse-family gates, not existence. Public references still conjectural. Serotine registration rejected AGENT_LIMIT. No Lean execution.

## Physical extension

Keep Run20's prefix, e mask, s=4k+2>=34, h=(s-4)/2, L=3s-2, u=s+1, and p=a|(6,12,6)|reverse(a), q=(1+x^u)p. Let m=(h-13)/2. Replace its fixed odd10 bulk by m arbitrary pairs (A_i,B_i), A_i in {10,11}, B_i in {10,11,12,13,14}, at indices 12..h-2. The final even coefficient A_c in {10,11} occupies h-1. The folded center a_h=3 and complements remain fixed: mirror even 12-A, mirror odd 15-B. All these indices have unchanged separated e mask; the pair stock changes actual q, not just digit splits.

For odd bulk j the three raw lane values are (B,A_prev+15-B,12-A_prev), sum27. Its lower digit capacity is max(B-9,A_prev-3)<=8, hence the upper capacity is >=19. This permits the required t_j=19. For even bulk j>12 the lanes (A,B_prev+12-A,15-B_prev) sum27, lower capacity max(A-9,B_prev-6)<=8, upper capacity >=19, so t_j=8 is feasible. At j12 and the fixed exterior boundary use Run20's unchanged interval; at h the lanes (3,A_c+3,12-A_c) have sum18 and permit t_h=9. Reflection gives the paired residue conditions, including fixed last two residues. Every new overlap has exactly one high coefficient and one low complement; its sum is between10 and18, so the binary retention condition C=(1+x^u)B is unchanged. Outside the bulk the Run20 carries and asymmetric9 interface remain intact. Thus the Run20 exact signed integration and recentered minus transfer apply with the same borrow mask and j4 mod9 alias shift; outer digits and strict quotient growth bounds are unchanged. There is a literal positive-factor birth and one retaining clock, not an all-time orbit.

In particular choose B_1=14, all other bulk symbols10. Unlike Run20, the complementary center triple survives. Actual integer checks at s34,42 verify both aliases, growth, recentered transfer, signed borrow stock, mod9 difference2, positive-factor retention, and four nonpalindromic rows. But a complete growing inverse does not exist.

## Drift obstruction for ALL such nonuniform odd/even stock

Use the exact recentered growing inverse transition G of Run19: state (p,a,b), choose d in {0,1}, r in [0,18], c=floor((r+a)/10), require floor((p+d)/10)=b and observed v=r+a+p+d-10(b+c), then next (r,c,d). No true center approximation.

Define E_t as the set of (t,0,0),(t-1,0,1),(t+9,1,1),(t+10,1,0) filtered by 0<=p<=18 and actual low carry compatibility (a=0 => p<=9, a=1 => p>=9). E_-1={(9,1,0)}, E_10={(9,0,1)}. Empty sets propagate. Fixed prefix q0..q11 gives E_3. The exact local table, independently executed in run21_check.js, has the following inclusions, where an out-of-range target means empty:

* For 1<=t<=10, G on (A,B) is contained in E_(t+B-A), with target index in [1,10].
* For 1<=t<=10, G on (A_c,3,12-A_c) is contained in E_(9-t) with target index in [0,2].
* For -1<=t<=2, G on reflected low pair (15-B,12-A) is contained in E_(t+B-A-3) with target index in [-1,2].

These are finite LOCAL carry transitions only (100 high,20 center,40 low inclusions). No enumeration over seed widths or stock strings. The center table allows precisely (t,A_c)=(7,10),(8,10),(8,11),(9,10),(9,11) when starting from the full E_t. For B_1=14,A_i=10 this gives t=7 and the complementary triple reaches E_2. This repairs the old six-triple exclusion, but is still not the true center.

If a growing inverse survives the full high stock, write D=sum_i(B_i-A_i); its state lies in E_(3+D). After the complementary center its state lies in E_(6-D). The low stock is read in reverse pair order, because it is the reflected complement of the high stock, so the total additional shift is D-3m. Thus survival to the end requires membership in E_(6-3m), with the index in [-1,2]. This cancels ALL nonuniform high-stock choices. For m=1 the terminal index would be3, forbidden. For m>=3 it is <=-3, forbidden. For m=2 it is0; the next fixed reflected prefix coefficients are (0,0,7,2) (complements of a11,a10,a9,a8), which kill E_0 exactly. All possible m>=1 are excluded before the actual center of q. This proves no growing inverse in the expanded Run20 grammar at any admissible s, not merely rejection of the selected stock examples. It does not exclude flat inverse ancestry, a different signed cycle or later rank renewal in another grammar.

## Next task

The cancellation identifies the obstruction: paired folded totals 12 and15 inject a -3 drift per reflected bulk pair regardless of the free stock. Stop extending this high/high grammar. Redesign the signed cycle to include low odd defect pairs (e_odd=0 yields folded total6 instead of15), or change lambda jointly with the central e choice. Derive exact high/low transfer for each new defect, compensating the accumulated -3 per ordinary pair and satisfying finite-support paired digit capacity and binary positive retention before true G center closure. A viable variable-length prefix alone is insufficient. Seek a repeated safe macro with genuine additional width, rank and quotient growth; no existence proof or all-time invariant.

Evidence: run21_check.js commit af6f192355144016d7c984754021991dd1d4e850, exact remote blob 5ed3668f046e0b48ba37601f330e00445816ed0e, 160 local inclusions plus prefix and exceptional suffix PASS; two selected original-integer groups s34 and s42, both aliases, complementary center crossed and rejection at indices18 and23. Executed exact JavaScript BigInt and local finite transitions. No expanded seed grid or Lean execution.
