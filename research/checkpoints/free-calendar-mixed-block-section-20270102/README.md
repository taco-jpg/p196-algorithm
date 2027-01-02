# Mixed temporal P53 block section with deterministic true-center evolution (2027-01-02)

OPEN. Paper reduction and exhaustive bounded-width computation, not a Lean kernel proof. Current main status inspected on entry (latest listed commit 00ead21e375fa3581fbaad3bde87906cf9f5f1aa); README and docs/CURRENT_STATE.md still report no accepted existence witness. Required free-calendar-periodic-quotient-20261231 README, original FoldedCarryTransducer/Definitions.lean, p53-t8-direct-closure.py, affine multistock and previous backward physical cap checkpoints reviewed. This tests mixed temporal blocks directly instead of requiring each 24-block to close independently.

## Deterministic section

Let the center-aligned inner row at phase t be U, optional even coefficient 2d, reverse(U), with w=length U and true parity p. Prescribe the original P53 root low carry l=L[t], high carry h=1-l, growth g=(t mod 4=0), shift s=p*g, root delay z=9*l for growth with s=0, 9*(1-l) for growth with s=1, -1 otherwise. L=(1,0,0,1,0,1,0,1,1,0,1,0) repeated. All columns q in 0..18, d in 0..9. These are inner columns, not the physical leading digit.

Normalize the full inner symmetric row beginning with actual incoming carry l. This produces low digits A_i, optional actual center C, high digits B_i indexed in reverse order, and final carry. Reject unless final carry equals h. Every physically accepted center-aligned column path must have precisely these digits and carries: forward normalization through the low half fixes its incoming center carry; the true center then fixes the first high-side carry; normalizing the reflected half determines all high carries. Conversely these digits supply the entire column path, subject to the growth-delay boundary check below.

Flat: U'_i=A_i+B_i, with center coefficient 2C when odd.
Growth from even: U'_i=A_i+B_(i-1), using B_(-1)=z. New odd center coefficient is 2B_(w-1), or 2z if w=0.
Growth from odd: require A_0=z (or C=z if w=0), then U'_i=B_i+A_(i+1), using A_w=C. New center is absent. This is the original shifted local constraint A=z, next delay A_(i+1); the last delay is exactly the real center digit.
In each case p'=p XOR g. These formulas follow from the original transducer equations and true terminal, not an independently guessed pair of carries or a padded center.

The resulting partial map is deterministic at each time, unlike the outward-to-inward column search. Compose the 24 actual phases into a partial map F on a finite block section with 19^w * 10^p possible inputs. Six growths restore p; the prescribed port profile repeats. A mixed return over 24*k is exactly a cycle of F, provided it stays within this direct center-aligned width. Consecutive blocks may have completely different coefficient words. Every finite center collar for this fixed P53 root architecture must meet this test at its width. Arbitrary outer stock length is not enumerated, and no compatible exterior or all-time seed is asserted.

A cycle would be a local center closure candidate for coupling to an actual nondepleting P53 exterior, not by itself a decimal Lychrel proof. In fact the stronger finite result below is that no TWO consecutive complete blocks are possible at these widths: every defined F(x) is outside dom(F). This excludes even a nonreturning 48-step center trajectory at those fixed widths.

## Executed results

Compile and reproduce:
    g++ -O3 -std=c++17 blocks.cpp -o blocks
    ./blocks 6 > run.jsonl 2> edges.txt
    python3 check.py run.jsonl edges.txt

w p initial_rows complete_block_edges
0 0 1 0
0 1 10 0
1 0 19 0
1 1 190 0
2 0 361 0
2 1 3610 0
3 0 6859 0
3 1 68590 0
4 0 130321 0
4 1 1303210 0
5 0 2476099 0
5 1 24760990 16
6 0 47045881 16
6 1 470458810 170

Total 546254951 enumerated initial rows across width/parity sections, 106796269 successful individual phase transitions (including prefixes ending in a failure), 202 complete block edges, zero cycles and maximum consecutive complete block count 1. The independent Python checker normalizes the entire inner symmetric row, checks all 4848 phases of the 202 emitted edges, and independently exhausts all 79640 initial rows at widths 0..3, matching all 24 phase-survivor counts and exact block maps. It also checks every emitted edge chain terminates and reports maximum chain length. This is a reproducible computation, not a kernel certificate; completeness of larger sections rests on the C++ full enumeration.

Separate scipy HiGHS integer feasibility scout for T=24,48,72, w=0..8, both parities, 0.3s limit per instance: 22 infeasible solver statuses, 32 time-limit statuses, no feasible witness. No solver infeasibility is used as proof; the deterministic section above replaces this weaker scout.

## Remaining gap

Width >=7, changing center-aligned architectures, and other root calendars remain open. No full physical renewal, no all-time safety certificate, no seed. Strong next constructive approach: synthesize wide mixed-block sections by pruning initial spatial prefixes using their exact 24-phase boundary relation; then seek F cycles without requiring individual 24-block returns. Local runtime did not have Lean/lake, so no kernel proof performed. Serotine status authenticated but did not confirm a vacant slot; no registration or interruption of other agents. No unqualified decimal existence or impossibility claim.
