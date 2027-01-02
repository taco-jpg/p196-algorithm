# Virtual stock contact quotient (2027-01-01)

OPEN. Exact paper criterion and executed JavaScript scout, not Lean verified. No decimal Lychrel witness. Current main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 reports unresolved; required free-calendar-periodic-quotient-20261231 README blob 6a3479530600c012fd178632b52cd794058515f7 and affine-stock-transport-20270101 README blob 395160a51f5f526c2d3a7e0ec7e756582e47b3d2 reviewed. Serotine status authenticated but did not disclose vacant capacity; no registration attempted.

## Exact virtual stock

Use original units-first symmetric coefficient row Q with a nonzero first coefficient, coefficients 0..18, and even central coefficient if odd. A marked maximal run of two equal coefficients a in the folded half, at position i>0, represents 2+k copies with k>=0, together with their mirror. Let j=i+1. Normalize the baseline with actual carries c, growth g, and actual output length n+g. Require both carries l=c[j], r=c[n+g-j] to loop on a. For growth, require Q[n-j]=a, allowing the high insertion to commute across that coefficient by the word equality a^k a = a a^k. The inserted low and high digit blocks then normalize to constant words with unchanged outgoing carries. Folding the mirrored output inserts k copies of y=2a-9(l+r) at cut j, which must be in the true folded half.

Let m be the length of the maximal y-run at the output cut, including m=0 if neither neighbor equals y. The next canonical shape has exactly two y at that location. Its extra reserve is k'=k+m-2. The exact edge is valid for k>=max(0,2-m). In particular virtual output contacts with m=0 do not create digits for free: they consume two reserve units, and the guard is mandatory. For m=1 the deficit is one, and m>2 recovers stock. The optional center remains the actual baseline center. The code rejects contacts at the leading boundary and requires both canonical rows to retain a coefficient >=10 and a coefficient outside {0,11}, which ensure safety under the original flat and growth palindrome criteria. Added copies cannot remove these witnesses.

If a nonempty sequence returns to exactly the same marked canonical state, let d_t=m_t-2 and B_t=sum_{s<t} d_s. Choose initial k>=max(0,max_t(guard_t-B_t)). A positive total gain makes all subsequent laps admissible. This gives a finite positive ordinary seed by normalizing the inflated initial row. All future original reverse-and-add iterates are safe. In fact length accounting gives 2 sum d_t = sum g_t for a closed canonical walk. The search retains negative increments rather than treating a virtual canonical row as a physical successor at reserve zero. This is a distinct relaxation of the prior affine transport generator, which required destination runs to exist and already meet its threshold.

## Reproduction

Node.js (no dependencies): node replay.js. Source blob 608156cc41723f7b94f143410d5857ea3419295d, commit f6e0a87b3193b078dfd2e7ed99f6aecd0b0828c5. Executed the same function with defaults 24000 attempts, horizon 100, fixed LCG seed 196.

- 23,877 admitted initial trials; 2,278,784 guarded symbolic edges.
- 174,579 zero-length virtual contacts, 8,161 stock-recovery edges (m>2), 1,326,360 negative increments.
- 79,544 expanded coefficient-row checks AND independent decimal BigInt arithmetic/nonpalindrome checks, no mismatch.
- 882 rejected transitions; maximum explored depth 100; no marked state repeat, no candidate.
- Terminal RNG state 2717280880.

These are symbolic edges with lower guards, NOT 2.28 million clocks of a single physical seed. Negative cumulative balances are not evidence of nondepleting renewal. The scout is finite and not exhaustive; it uses one marked stock, random short initial shapes, conservative boundary exclusion and a 300-coefficient canonical width cap. No formal Lean execution took place. Next target: multiple virtual stocks and independent birth/merger contacts to balance deficits, or targeted synthesis of a return with positive gain rather than random long trajectories.
