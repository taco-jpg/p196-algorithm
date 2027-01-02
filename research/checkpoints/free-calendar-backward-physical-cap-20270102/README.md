# Backward physical cap synthesis with free temporal calendar (2027-01-02)

OPEN. Paper argument and external Python computation; not a Lean proof. Main checked at 488e9f4acbd9c19b70645070d4c8a5bbbdd7e749; README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 reports no accepted witness. Required free-calendar-periodic-quotient-20261231 README blob 6a3479530600c012fd178632b52cd794058515f7; central-stock-alias checkpoint and original FoldedCarryTransducer/Definitions.lean reviewed. This is a backwards synthesis of cap words, not another fixed-calendar forward random search.

## Uniform guarded inverse construction

A tile state consists of nonconstant q of length p, actual total coefficient width residue r modulo 2p, cyclic carry C, normalized tile digit d. The coefficient row is H, then q indexed by absolute low-side index, then reverse(H). Require first coefficient positive, q[j]=q[(r-1-j) mod p], even q at the true odd center, and normalization carry into the stock C[|H| mod p]. A canonical guarded cut removes matching outer tile letters only when the carry before the removed letter also agrees. This is important: a coefficient match alone is not a guard. Nonconstant tiles have unique cyclic carries (a coefficient other than 9 synchronizes both possible carry states).

Given target tile Q,R and cap H', enumerate g=0 or 1 and all source tile states satisfying
R=r+g mod 2p,
Q[j]=d[j]+d[(R-1-j) mod p].
At each low-side column k start with exact source physical ports (l,h,z)=(0,g,1 if g else -1). For source coefficient x in 0..18, first x positive, enumerate v=0,1, require B=x+v-10h in 0..9. Put (u,A)=divmod(x+l,10). Match the required target coefficient y with A+B (flat) or A+z (growth). The next ports are (u,v,B if growth else -1). These are the original transducer constraints, including the actual high carry and delayed digit, not independent left/right guesses.

At a cut k at least the target guarded width, join an exact source tile only if l=C[k mod p], h=C[(r-k) mod p] and (on growth) z=d[(r-k) mod p]. Then both carries continue through the periodic stock. For every sufficiently long width congruent to r modulo 2p, the interior emits Q on the true mirrored axis. The original terminal is automatic: even source width has identical two carry indices at the true center; odd source width has an even central coefficient, actual low carry, and correct high carry by the cyclic normalization. Growth from an even width emits central 2z; growth from an odd width emits the adjacent A+z pair, with its mirrored mate. All outer digits and both physical carries are retained. Thus the edge is uniform in stock size, not inferred from two finite examples. For nonpalindromicity, a mismatch in the outer region is unchanged by increasing width by 2p; a mismatch wholly in the periodic region persists in the same phase. Taking width at least 2*(W+2)+4p ensures a full periodic comparison interval. The arithmetic comparisons are independent controls, not the proof of uniformity.

Completeness within the chosen architecture: if both guarded cap widths are at most W and a physical uniform edge exists, take k=max(1, target cut, source cut+1). This is at most W+1 (W>=1). The extra source stock letter ensures the growth delay is in the periodic region. All actual exterior source columns appear in the inverse enumeration, and canonical guarded trimming recovers the source cap. Target states with constant tiles are outside this graph. No bound on time or growth calendar is imposed by a completed reverse closure.

A directed cycle gives a positive net width increase: if all g=0, repeated canonical state at fixed width repeats the integer, impossible for positive ordinary reverse-and-add. Choose a finite starting width sufficiently large for all phases, respecting r. Since each lap adds width and restores the guarded state, it can repeat indefinitely with the same exact carries, true center and digit mismatch. This would establish a finite positive Lychrel seed. The code finds no such cycle.

## Executions

Run Python 3:
    python back.py 3 5 1 100000
    python back.py 3 8 1 500000
    python back.py 4 6 1 1000000
    python forward.py 3 1 100 40

Completed backward searches, all anchor cuts <=1:
p W tileStates safeRoots visited remaining prefixNodes edges independentArithmeticChecks cycles
3 5 1566 10444 12001 0 152026 2778 5556 0
3 8 1566 10444 21710 0 509610 12487 24974 0
4 6 15768 120842 161067 0 2547354 61026 122052 0

The p4 tile count is not used for the conclusion; see executable ROOTS line for the exact count. Each reverse closure excludes all temporal cycles visiting a guarded anchor cut <=1 and staying within its respective maximum cap W, under the stated nonconstant single-tile architecture. Not a global all-width exclusion. Across completed runs: 194778 visited states, 76291 edges, 152582 arithmetic comparisons (overlapping runs are not unique samples).

The complementary forward run from all 14094 p3 guarded roots of cut <=1 (including initially palindromic ones) gives 9021 palindrome outcomes, 1857 homogeneous-tile exits, 3216 cap-limit exits, 152081 distinct checked symbolic transitions, maximum observed cut 44, max 88 clocks, zero cycles. This is a bounded diagnostic; homogeneous exits are not claimed to be palindromes. Forward phase agreement checked at two widths. The 3216 escaping roots are not eliminated for all widths. Separate attempts at p3 W12 anchor2, p3 W8 anchor2 and forward p3 anchor2 were interrupted by execution limits, no exhaustive conclusion from them.

Remaining gap: cap returns that avoid narrow anchors, or grow without bounded cap but keep a nondepleting physical stock via a second periodic domain or changing tile. No existence witness. No Lean/lake executable in local runtime, no new kernel-verified result. Serotine status authenticated but did not establish an available slot; did not register or stop other agents.
