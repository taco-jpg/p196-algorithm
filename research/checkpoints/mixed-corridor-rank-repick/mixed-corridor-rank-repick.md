# Mixed-corridor rank doubling by a genuine same-next repick

## Exact scope

For every block size s=r+3≥3, put X=10^s, J=X/10, U=(X−1)/9 and n=22U. The positive finite root P is the decimal block word (low first) from row sp below, with 2n repetitions. Its width is (8n+4)s. It is a Pal9 trailing-zero source: P=10^s·9B, where B has literal palindromic dense-one/zero blocks 1110 repeated 2n times followed by 111 (each 1 denotes s ones). The seven authentic reverse-and-add clocks from P have widths W,W+1,W+2,W+2,W+2,W+2,W+2,W+3. At the last row, a simultaneous reflected digit redistribution creates a different, same-width actual positive representative P′ divisible by 10^(2s)−1, with exactly the same literal reverse-add successor. This is a true finite safe-component edge and rank doubling, not multiplication of an edge or an infinite trajectory.

Lean 4.19.0, original `Lychrel196.step` and `Palindrome`, independently replayed strict and with official lean4checker. Immutable source blob 2aa20501e4167a1762672ffd5e96f0a92684e978. All eight printed endpoints use only propext and Quot.sound. Imports the verified DerivativeAmplitudeReset and P196.Foundations.SafeComponent. `rooted_rank_gain` gives original SafeComponent.Connected, exact rank-2s divisibility, Full original/repick width bounds, and both nonpal endpoints; `width_gain` gives the +3 physical width. The original seven source rows and final row/repick are nonpal in Lean. The shared literal successor is additionally nonpal by the elementary leading/units bound below; the exact supplemental `SharedSuccessorSafety.lean` theorem `common_next_safe` also independently strict + official kernel PASS using only propext and Quot.sound (blob d548bed59214ee5cc18c74a4a3d97907484911ee).

## Block certificate

Each row is a low-first prefix of two X-blocks, a four-block middle repeated 2n times, then a two-block suffix, then the indicated leading cap of d decimal digits. M=X−1.

|row|prefix|middle|suffix|cap|
|---|---|---|---|---|
|sp|0,M|M,M,0,M|M,M|none|
|sf|M,X−2|M,0,0,M|M,0|1|
|s0|0,X−11|M,10,0,X−11|M,M|10|
|s1|X−99,X−12|M,109,0,X−110|M,98|11|
|s2|X−88,X−23|9J−1,119,J,X−120|M,87|22|
|s3|X−66,X−45|8J−1,228,2J,X−229|M,65|44|
|s4|X−22,X−89|6J−1,446,4J,X−447|M,21|88|
|s5|66,X−176|2J−1,882,8J,X−883|M,X−67|175|

An exact Carry Trace in Lean proves each local normalized block equation A+10^d rev_s(B)+cin=C+X cout, plus the leading cap equation. Each middle block returns its entering carry; arbitrary repeats therefore compose with actual width and actual reversal. The low two-digit residues of the rows are 0,99,0,1,12,34,78,66 respectively. Comparing successive values with twice their predecessor modulo100 proves nonpal of all rows sp…s4; s5 has reversal ending71 and itself ends66.

Repick: on the first n middle blocks change 882→883; on the opposite final n middle blocks change X−883→X−983. The changes are exactly reflected digit pairs (2,1)→(3,0). No digit is outside [0,9]. In a middle block, raising 882 adds X; lowering X−883 adds −100X³. The corresponding reflected evaluation changes are −V and +100V X², where V=X/1000; after the real leading cap factor 1000, each reflected pair cancels exactly. Thus both representatives have the identical literal next integer.

Let H=X²−1. The unchanged middle blocks are zero modulo H: their alternating even/odd coefficient sums give (X−1)+X(X−1)=H. The prefix+176X is 67 modulo H; the suffix plus the leading cap 175 plus66X is 175 modulo H. Hence the old endpoint is congruent to −242(X−1) modulo H. Each selected pair adds −99X modulo H because its low position is (4j+3)s and its reflected position has exponent 2−(4j+3)s modulo 2s. For n=22U, 99n=242(X−1), hence −99nX≡242(X−1) modulo H, exactly cancelling the residual.

For the common next, write T=X^(8n+4). The old endpoint belongs to [175T,176T); its true reverse belongs to [660T,670T), since the low first block is 00…066 and the actual leading cap has width three. The sum is between 835T and846T, so begins8; it ends7, since 66+571 has units7. Thus the shared successor is nonpal as well, entirely independently of a longer trace.

## Exact literal audit

Run `node verify_corridor_rank_repick.js`. The independent checker validates all rows, actual widths, nonpal, each reflected marker, precise residue and common next. 64 small arbitrary-repeat cases and the full s=3 count case (n=2442, 58,620-digit root, 58,623-digit repick) pass: 65 cases,585 clocks,753900 literal digits, original residue758241, repick residue0.

No all-time safe orbit or recursive return to a wider source has been established. The rank-2s quotient has additional signed ramp/debt structure, so divisibility alone is not a renewal theorem.
