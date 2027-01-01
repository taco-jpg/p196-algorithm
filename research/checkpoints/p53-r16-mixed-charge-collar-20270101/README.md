# Mixed 48-clock P53/R16 physical collar with alternating charge (2027-01-01 UTC)

**OPEN.** No decimal Lychrel witness or new Lean theorem. Checked main's recent commits through 97dc87d8557b0a128e58bd6d643e653e0575df0a and the root README: no accepted existence proof. Read the free-calendar-periodic-quotient-20261231 and all-period-prefix-lift-20270101 checkpoints. This is a distinct exact bounded synthesis between the known stationary P53 exterior and the previously independently kernel-replayed R16 growing body (a9a9a2814985e1a5b1f79c048b35b856c2795d4d, R16GrowingMirrorGlue.lean), not the direct P53 true-center cap search.

## Physical construction

Let the fixed collar width be w>=1. Use T=48, g=1 iff t=0 mod 4, s=1 iff t=4 or 12 mod 16. q[t,i] in 0..18, l[t,i],h[t,i] in {0,1} and z[t,i] in 0..9 at growth. At each column A=q+l-10u and B=q+v-10h are actual digits (0..9), where (u,v) are the next inward carries. The next coefficient is A+B at F, A+z with next delay B at G,s=0, and B+next_z with A=z at G,s=1. These are the literal physical folded equations in the moving collar. The 5-bit unsigned encoding is exact: q+carry <=19, and a negative difference wraps into 22..31, excluded by the bound <=9; sums of two digits <=18 do not wrap. All 48 phase rows close, allowing arbitrary nonidentical temporal blocks.

The exterior cut is Opp9 with low carry p=L[t mod 12], high 1-p, pending high digit 9p at unshifted growth or pending low digit 9(1-p) at shifted growth. The body cut uses precisely the 56 published R16 frame start codes. In shifted growth, the last collar column's B is the original R16 start delay, and the moving cut's z is the actual first low body emission (FIRST[r]+l)%10. Consequently the last shifted collar output is the genuine R16 guard; no artificial extra cell or guessed center. At unshifted growth use original R16 start delay as is. The source and target parity of each body row are fixed by the verified R16 frame. Independent check.py reconstructs the entire symmetric body, performs true integer normalization, verifies the outgoing high carry, literal center/extra digit and next body for every frame at six reserves. It also reconstructs the actual stationary P53 head, including its leading overflow.

A satisfying full collar yields, for arbitrary exterior stock reserve k>=1 and fixed independent R16 reserve j>=0, a true symmetric coefficient row with half P53 ++ 9^k ++ collar ++ R16body(j), and genuine R16 center. Every shifted growth adds one 9 to the outside stock: the source collar's first A is 9(1-p), so the old first collar position receives A+9p=9, while the remaining shifted collar output includes the actual body guard. There are six such shifts per 48 clocks. All other steps keep the outside reserve. The R16 stock has zero net depletion. Thus the complete row returns with k+6, j unchanged. Every body row has a high coefficient other than 11, and the original two Bad patterns (carry-free and growth-degenerate) are excluded; the original carry criterion ensures the corresponding ordinary images are nonpalindromic. A symmetric row with even true center and nonzero first coefficient is realizable by actual digits (choose pairs summing to q with a nonzero most significant digit, center q/2); the first normalized ordinary image would be a finite positive Lychrel seed. No collar satisfying these conditions was found. This is a sufficient paper reduction, not a new formal proof.

## Alternating-charge constraints (width-independent necessary signature)

Write S(q)=sum_i q_i and H(q)=sum_i (-1)^i q_i, E=(-1)^(w-1); subscript 0 is the outer cut and w the inner cut. For F, G0, G1 respectively the correction to S(q')=2S(q)+l0-lw+hw-h0 modulo 9 is 0, z0-B_last, A_body-A_first. This follows by summing both normalization equations, with all internal carry contributions divisible by 9. For the given P53/R16 boundaries all frame choices have the same correction modulo 9 after including endpoint carries; the closure charge at T48 is zero, so this necessary charge does not itself exclude the construction.

Modulo 11, since -10=1 and adjacent signs cancel, H(A)=H(q)+l0+E*lw, H(B)=H(q)+h0+E*hw. Hence:

- F: H(q') = 2H(q)+l0+h0+E*(lw+hw).
- G0: H(q') = l0-h0+E*(lw-hw)+z0+E*B_last.
- G1: H(q') = h0-l0+E*(hw-lw)+A_first+E*A_body.

Each R16 frame choice yields the same boundary residue. At growth the coefficient of H(q) is zero, giving an exact deterministic reset. Evaluating the signature at T48 gives a 16-phase repeated alternating residue:
odd w: [10,10,10,10,10,7,6,3,8,8,8,8,8,0,1,4];
even w: [10,10,10,10,10,2,3,6,1,1,1,1,1,9,8,5].
So mixed 16-blocks must share this residue in each phase even when their column words differ. The optional CHARGE=1 encoding adds all 48 constraints, without imposing equality of the mixed blocks. Shift the signed sum by a multiple of 11 and use a sufficiently wide bitvector to avoid wrap. This is an exact necessary constraint derived from the physical boundaries, not a search heuristic.

## Executed results and reproduction

Python3 + system libz3 (ctypes), QF_BV tactic. No Lean toolchain locally. Commands:
    python3 solve.py 1 16 5000 4
    CHARGE=1 python3 solve.py 6 11 12000 3
    CHARGE=1 python3 solve.py 7 9 30000 3
    python3 check.py

Unaugmented widths 1,2,3,4,5 UNSAT; widths 6..16 UNKNOWN timeout (5 sec).
Charge augmented width 6 UNSAT 4.979 sec; widths 7..11 initially UNKNOWN (12 sec).
Longer charge run width 7 UNSAT 18.485 sec; width 8 UNSAT 29.098 sec; width 9 UNKNOWN 30.128 sec.
All three runs had SAT width-3 stock-to-stock positive controls; check.py independently checked the final model's 144 integer column transitions. These are solver results, not certified refutations; no UNSAT proof trace or independent Lean replay. Width zero is separately incompatible at phase 1 (P53 low/high 0,1 vs R16 required 0,0), but was not sent to solver.

check.py output:
    P53 exterior: 12 exact edges
    R16 exact body/true-center controls: 336 across 56 frames
    Independent integer checks of SAT stock control: 144
    Charge identities on random exact normalization columns: 60000

Published solve.py blob b1a9b987b6a2d3dfd630aa4555e12a071d94dc86 and check.py blob 54fd86c2b7899ecd77e24d6d7a9dfceef308b0b8 match executed local files. SHA256 respectively 066a11101fcc003440f992057eec20d1f4382455c4bd810db67fee8366f9c97e and 3f314ea48a5424bd79f17d22e4e3a16528aa97833c819a31fa1c3deffc474f36.

Serotine status authenticated but did not disclose slot availability; no registration or displacement. Next: combine the fixed alternating-charge signature with exact two-sided spatial transfer pruning or a compressed temporal sheet interface, to search wider collars without erasing the mixed-block correlations. Other exterior profiles, width>=9 and larger temporal multiples remain open. No claim about 196 or global existence.
