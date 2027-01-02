# Maximal central-stock nondepletion and flat alias gate (2027-01-02)

OPEN. Paper proof and computational diagnostics, NOT a Lean kernel proof. Main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 reports no accepted existence witness. Required free-calendar-periodic-quotient README blob 6a3479530600c012fd178632b52cd794058515f7 and mixed-growth-18-interface README checked. Original folded transducer Definitions.lean checked.

## All-width homogeneous central-stock obstruction (paper argument)

Let the physical symmetric coefficient row, units first, be U s^m rev(U), with nonempty U, last coefficient x != s, first coefficient positive, m>=2, all coefficients in 0..18, genuine even odd-center coefficient. Assume the incoming carry c into the stock is stable, (s+c)/10=c with integer floor, c in {0,1}. Thus all stock digits are d=s-9c. Write g for actual overflow. The next physical symmetric coefficient row contains a centered stock of s'=2d, length m-g. This is its maximal centered homogeneous stock, not just a lower bound.

For flat g=0: let b be carry entering x at the low side and v carry leaving its high mirror. The emitted mirror sum is 2x+b+c-10(c+v). If it equals 2s-18c, parity forces b=c. Since floor((x+b)/10)=c and b=c, also v=floor((x+c)/10)=c. Equality then gives x=s, contradiction.

For growth g=1: the first low boundary pair adjoining the centered overlap has output d+(x+c)%10. Equality to 2d forces x=s modulo 10. Both floor((x+b)/10)=c and floor((s+c)/10)=c; because b,c are binary, x=s±10 cannot satisfy these two constraints (the only threshold ambiguity is at 9, and 9±10 is outside 0..18). Hence x=s, contradiction. Symmetry excludes the other boundary too. Actual true center is retained because the overlap length decreases by exactly one on a growth. This covers odd s in even-length stock too, including s=9 with either stable carry. The next stock is even.

Consequently ANY indefinitely guarded nonempty-exterior homogeneous center architecture, including temporally changing s and arbitrary exterior widths, has m_t=m_0-sum(g). Actual positive ordinary iterates strictly increase, hence unbounded width and infinitely many growths. A finite stock cannot persist forever. This is an all-width obstruction to this construction only, not to other decimal Lychrel orbits. In particular the preceding mixed-growth central-18 interface cannot replenish its central stock at any connector width. Escape is possible by losing the stock/guard and later creating another; no claim about that case.

## Constructive escape: nonconstant central periodic tiles

At a flat boundary let b be low incoming, l low outgoing, h high incoming and v high outgoing, all binary. Match a prescribed output z with source coefficient x, so z=2x+b+h-10(l+v). For an alternative source y with the same inner carries l,h, parity forces its low incoming carry to equal b. Therefore y-x=5(v'-v). A genuine alias can only occur at the high carry threshold 9 while retaining the low carry. Exhaustively and algebraically the only unordered distinct pairs are {4,9} with (b,h,l)=(0,1,0) and {9,14} with (b,h,l)=(1,0,1); both output z=9. These aliases can absorb exterior coefficients into a periodic center, unlike homogeneous centers. At a growth boundary the mirror digit congruence and fixed low outgoing carry forbid a distinct source coefficient as above. Thus nondepletion requires flat alias absorption to compensate growth.

Tile state (q,r,C) uses periodic coefficient word q of length p indexed from the units position, actual total width mod 2p r, and cyclic binary carries C. Require q[j]=q[(r-1-j) mod p], and if r odd q[((r-1)/2) mod p] even. Let d be normalized periodic digits. For g=0,1, R=(r+g) mod 2p and Q[j]=d[j]+d[(R-1-j) mod p]. Retain every cyclic carry solution for Q, so the graph is an overapproximation; it does not assert an actual exterior. Enumerate all such states p=1..5 and SCCs; require a growth edge and a flat alias edge internal to the same SCC as a necessary condition for a periodic center return with nondepleting physical stock. Counts:
p states edges growth-SCCs growth-and-alias-SCCs
1 30 60 4 0
2 420 880 4 0
3 1656 3312 7 3
4 15888 31936 11 2
5 52350 104700 7 3

For p=3 one admissible alias tile is (4,4,10), r=5, C=(1,0,0), index 1, 4->9. There are three eligible abstract SCCs, of sizes 108,216,756. No full physical return follows from SCC membership.

Independent physical control: 100000 deterministic random trials, 44732 accepted source rows with guarded canonical homogeneous stock, all passed exact stock length, both boundary mismatch, true center and integer reverse-add equality. Targeted sampled physical search starting from 7810 alias tile states p=3..5, 24000 attempted roots, 11312 guard-valid nonempty heads, 13045 edges with identical normalized transition at two expanded stock lengths, 46 positive-stock steps, max 11 clocks, zero normalized returns. All 11312 trials eventually invalid or too short in the finite expanded model. These two-size checks are diagnostic, not a uniform expansion proof. No physical cycle, no existence witness. A promising distinct next target is backward synthesis of actual cap preimages at the flat alias gates, with nondepleting stock and exterior closure.

Lean and lake were absent in local runtime; no compilation claimed. Serotine status authenticated but did not expose available slots; no registration or other agent interruption. Source reproduction is saved separately if repository concurrent updates permit.
