# Q20 to robust chiral p3: canonical moving seam and free shift

**Status: PAPER PROOF of a conditional physical all-time assembly; COMPUTED scoped seam-graph exclusions and SMT diagnostics. No decimal Lychrel witness, no result about 196, no new Lean kernel acceptance.** The original definitions are unchanged. Serotine registration returned AGENT_LIMIT, so this lane could not check private claims or post milestones; no other agent was retired. Local Lean/lake was unavailable.

## Exact backgrounds and physical recurrence

The actual period-20 rooted exterior is the 39-column prefix and 20-column tile in [decimal-wake44](../../../reports/periodic/spatial-20-gliders/decimal-wake44.md). Its alternating growth calendar starts G,F, and its absolute coefficient profile returns after eight clocks. The true chiral terminal is the first cycle of RobustChiralCenter.lean, exact blob 48c6ed6d6373f0ffb092cab885c2b47a51813353, starting at phase 1 (G). At that phase the body is (9,0,18), the actual even terminal suffix is (9,0,18,9,0,13). The three spatial rotations are accommodated by the position of the true center, not a fictitious terminal port. Both backgrounds have no adjacent coefficient nines at any phase.

For an actual folded pair coefficient q_i, let l_i be the low incoming carry and h_i the high outgoing carry. The exact identities are

    l_(i+1) = floor((q_i+l_i)/10)
    h_i = floor((q_i+h_(i+1))/10)
    L_i = (q_i+l_i)%10
    H_i = (q_i+h_(i+1))%10
    q'_i = L_i+H_i            if F
    q'_i = L_i+H_(i-1)        if G and i>0
    q'_0 = L_0+1              if G.

The leading port is l_0=0, h_0=g. At an even true center h_n=l_n. At an odd true center digit c, h_n=floor((2*c+l_n)/10), and its normalized digit is (2*c+l_n)%10. On even G the new middle digit is H_(n-1); on odd G the extra pair is H_(n-1)+(2*c+l_n)%10, and the new width is even. These are precisely the ordinary symmetric coefficient addition and refolding, as in the original FoldedCarryTransducer definitions.

## Canonical interface and sufficient all-time criterion

Extend the two periodic backgrounds on the integer line only for interface arithmetic. A state has exterior A on the left, a finite collar Q, and interior B on the right. Define a as the first disagreement with A and b as one plus the last disagreement with B, taking b=a if the agreement intervals overlap. Record the actual collar q[a:b]. Any row with two such asymptotic backgrounds has a unique normalized state of this kind.

A non-nine forces its carry independent of the incoming bit. Since neither periodic background has adjacent nines, three genuine periodic cells on each side suffice to compute the exact next canonical interface. No chosen incoming stream is accepted in place of these periodic carries. In F a change of high residue can reach two positions into the left periodic body; the three-cell halo retains this effect. In G the high residue is delayed one site; the same halo contains the effect. The output outside the halo agrees with the prescribed next backgrounds, and the new cut is found by exact comparison with both. This is a deterministic local dynamics; the outer and inner periodic bodies need not be simulated to infinite width.

A normalized key comprises time mod 8, the outer periodic profile at the cut, the inner periodic profile at the cut, and the complete finite collar. The three inner rotations at a given time mod 8 cover its absolute time-12 orbit. Therefore equality of two keys means the complete interface repeats after translation. Let T>0 be the period and D the signed translation toward the center. Time mod 8 implies T is a multiple of 8. The primitive period-20 exterior requires 20 divides D. The physical center advances T/4 pairs. The chiral terminal returns relatively every four clocks with its body rotated by the center advance; hence 3 divides (T/4-D). The exact same conclusion is visible in the twelve-phase table: each four-clock block adds one folded pair, and after twelve clocks three added pairs form a complete tile. Neither stock can deplete if

    0 <= D <= T/4.

A returning key with this inequality is sufficient, not merely a necessary local condition. Choose actual finite exterior and interior stock lengths large enough that all intermediate collars, cut motions and periodic reset guards are disjoint from the genuine head and center over the entire T-clock block. This is possible because there are finitely many phases. At wrap, the outer stock gains D/20 copies, and the inner stock gains (T/4-D)/3 copies. Both are nonnegative; at every later wrap the same argument applies with the extra whole copies. Concatenate the actual rooted exterior, the collar, and the verified real center; the reset guards make the carry walks coincide at each cut. Thus induction supplies every ordinary reverse-add step. All phases have an odd coefficient in the first 39 pairs of the genuine exterior, so mirrored decimal digits differ. At phase zero realize each pair q as high digit min(9,q) and low digit q-min(9,q), with the real even center. Its leading digit is nonzero and its first coefficient is 17; it is a finite positive nonpalindromic integer. The induction would prove the original DecimalLychrelExistence, including time zero. The bi-infinite line is not itself asserted to be a decimal seed. The missing premise is an actual nondepleting returning key, followed by original Lean 4.19 integration/checker and kernel replay.

The model is not restricted to period 80: D=20 permits T=80,104,128,152,..., with respective inner gains 0,2,4,6,... tiles. The deterministic normalized graph accepts arbitrary T and arbitrary intermediate cut motion, unlike a fixed shift schedule.

## Executed results

The self-contained graph source is canonical-q20-chiral-graph.cpp (publication 36101c6300160d9e0b5bda983f7a30ae18e67474). It enumerates all canonical phase-0 collars of lengths 0..W across all 20 outer offsets and three inner rotations. It follows the exact deterministic normalized state until its width exceeds W, a previously rejected state is reached, a cycle is detected, or maxT is reached. Memoized dead states only follow an actual width exit or a nonviable cycle; a time-capped path is not marked dead. A cycle with viable D is reported rather than discarded.

    W=3: seeds=389880 visits=399800 cycles=0 width_exits=362182 capped_paths=0
    W=4: seeds=7407720 visits=7521642 cycles=0 width_exits=6831952 capped_paths=0

Consequently the tested exact finite graph contains no all-time bounded canonical collar of width <=4 for these backgrounds and calendar, at any temporal period. This is a native computation plus the above finite reduction, not a Lean-certified universal no-go for moving interfaces. An arbitrarily wide or nonperiodic collar remains open. The three-cell implementation was independently compared against a 24-cell-halo implementation on 100,000 random collars/phases/rotations; all exact cut and collar outputs agreed. Independently checked 80 actual head phases (8-period, odd witness every phase), and 80 actual local center phases (relative return with +20 folded pairs). 10,000 ordinary positive integer reverse-add/fold comparisons independently verified real growth and center formulas.

The freely moving fixed-width SMT model free-shift-q20-seam.py (publication 22028527221d9e66a539c0cc0ae52a3494f93329) leaves both initial spatial offsets free. On each G it chooses d=0 or 1; on F d=0. Over T=80 the total drift is 20. Its current and next rows are linked with exact 5-bit coefficient arithmetic and Boolean carries, including the physical delayed high residue. It constrains two periodic output cells to the left and right; outside those cells the no-adjacent-nine reset argument applies. The phase variables update by the chosen displacement. The terminal wrap is exact, not just an equality of digit mass.

    libz3, timeout 3000 ms per query, all offsets free:
    W=0,1,2,3 UNSAT
    W=4,5,6,8,12 UNKNOWN
    W=16,24 UNKNOWN in the preliminary less-constrained halo query.

The W16/24 preliminary query omitted the second left periodic output constraint; its UNKNOWN result supplies no information for the corrected query. No solver proof objects or Lean replay were obtained. The canonical graph separately handles all shifts and periods at W<=4.

Two further discovery-only probes (not certificates): 655,587 deterministic steps across all pure joins and one-column collars plus 1,500 random collars, no returning normalized key before 400 clocks or width cap 300; a direct target-return mutation search at W24, D20, 12,000 trials each, best mismatch counts 83/106/125 at T80/104/128. These are not exhaustive results and are not used in the paper proof.

## Alternating charge as a sound redundant constraint

For a G output window of N cells beginning at old coordinate k, the alternating coefficient sum (first sign positive) modulo 11 equals

    q_(k-1)+l_k+h_(k-1)
      +(-1)^(N-1) * (q_(k+N-1)+l_(k+N)+h_(k+N-1)).

Indeed the q terms from L_i and H_(i-1) cancel internally, and -10 is congruent to 1 mod 11 so both carry streams telescope with alternating signs. If the window includes three periodic cells each side, all boundary terms are fixed by the background phases and chosen motion. Subtract the known padding charge to get the actual collar's alternating charge. This provides a redundant pruning constraint, not a replacement for the true carry equations. A 3000 ms query with this constraint remained UNKNOWN at widths 4,5,6,8,12,16,24 (widths 2 and 3 UNSAT); no claim of an all-width obstruction.

Next mathematical target: a nondepleting normalized cycle with a wider or different periodic exterior, or an exact nonperiodic renewal that maintains the disjoint finite head and actual center. The current conditional criterion, finite graph and solver diagnostics do not establish existence.
