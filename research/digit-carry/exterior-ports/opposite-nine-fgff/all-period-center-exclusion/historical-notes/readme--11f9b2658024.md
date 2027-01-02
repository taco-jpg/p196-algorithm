# All-period center exclusion for the stationary FGFF exterior

2027-01-01 Pacific. Paper reduction plus executed finite Python certificate, **not Lean-kernel verified**. This closes the center gate for the particular 53-pair FGFF exterior and ascending opposite-gap port schedule A=010010101101, including arbitrary initial finite suffix width and arbitrary eventual period. It does not exclude other calendars, other port schedules, or contact-generated renewal.

## 1. Exact reduction to eventual tight periodic orbits

Use the original decimal reverse-and-add folded coefficients, with true center c absent for even width and twice the middle digit for odd width. Take a persistent opposite-port nine gap, with ascending bit a=A[t mod 12], descending bit 1-a, and G at t mod 4=1. Strip all leading nines from the center-side suffix; let K be its length in ordinary pairs, epsilon its true center parity, L=2K+epsilon. Normalize by complementing q -> 18-q and both bits iff a=0. A nonempty valid normalized suffix starts in 0..8. In this chart the entering ascending bit is 1, descending outgoing bit is 0, and the preceding gap digit used for G is 9.

For any window of d ordinary cells, compute both possible descending incoming bits at the far end. The ascending normalization is exact. The flat output is X_i+Y_i; the growth output is X_i+Y_(i-1), including the preceding gap digit. Complement the resulting cells iff the next phase changes chart orientation. Thus the first d output cells are known without guessing the true center. When d=3, project the next minimal word by allowing every missing coefficient after stripping the initial run of nines, charging r=min(actual strip length,3). This gives a superset of every actual transition between suffixes of at least three cells.

The earlier min-plus calculation is reproduced in audit.py: the minimum-cost vector starting from all vertices at each phase translates by +3 after 24 clocks at the displayed finite witness (induction by min-plus translation invariance). It follows that for every excursion staying in K>=3, K_end<=K_start+2; globally K<=max(K_initial,3)+2. The exact true-center closure from all K<=2 entrances (47,652 entrances, 56,081 visited phase/suffix states) has no recurrent cycle. This is re-executed here, rather than presumed from a sample. Consequently a persistent orbit must always have K>=3, and its bounded, deterministic minimal suffix state and phase eventually repeat. A physically valid cycle cannot hide arbitrary extra nines in its state: those nines transmit both specified ports and supply the same preceding gap digit at each step.

Let D(t,v) denote the min-plus vector starting at phase zero. Set H_t(v)=2D(48+t,v)-G(0,48+t) for t=0..23, with H_24=H_0 as checked by exact vector equality. Every projected edge v->w satisfies

    2r-G_t+H_t(v)-H_(t+1)(w) >= 0.

If R is the actual number stripped, then L'=L+G_t-2R. Hence along a full periodic suffix orbit the sum of these nonnegative reduced edge costs plus the nonnegative integers 2(R-r) telescopes to zero. Every edge must be tight and R=r. The same conclusion holds eventually on a bounded infinite trajectory by telescoping with bounded endpoints. Delete vertices with zero incoming or outgoing degree repeatedly; no directed cycle is removed. Deduplicating parallel edges leaves 427 vertices and 601 edges (the previous 734 count included multiplicities). All surviving edges have r=0 or r=1.

## 2. Nested window lifting, not a cap-width scan

Inductively, suppose a recurrent physical suffix never has fewer than d-1 cells. Its phase and first d-1 normalized cells traverse the trimmed graph C_(d-1). To treat cycles whose minimum width is at least d, extend each surviving source window by one arbitrary coefficient in 0..18. Calculate the exact known output of these d cells with both possible far-end descending bits. Require the actual stripped count r and the target (d-1)-window to agree with an edge of C_(d-1).

When r=0, the entire target d-window is known. When r=1, the first d-1 target cells are known, and only its last cell is arbitrary. The old core contains no other r. In either case keep every allowed completion, then trim zero-degree vertices. This is a necessary projection, even if the descending bits chosen for different edges cannot coexist physically. It never requires a spatial bound on the unexamined tail.

Executed deduplicated graph counts:

    depth   vertices  edges   r=0   r=1
    3          427      601   469   132
    4          856     1235   904   331
    5          737     1036   784   252
    6            0        0     0     0

Therefore no full physical suffix cycle can have minimum width >=6, regardless of its maximum width, temporal period, or true center.

## 3. Exact minimum-width closure

The remaining possible cycle minimum widths are d=3,4,5. At a clock realizing its minimum, the *entire* normalized ordinary suffix is precisely a surviving d-window of C_d. Try each of its eleven possible true centers (absent, or raw 0,2,...,18). No other starting state can occur at the minimum of such a cycle. For every subsequent step, use the exact whole-suffix arithmetic from the actual raw center, verify the outgoing port, strip all initial nines, and reject a step if it drops below d or if its actual r and the two depth-d windows fail the core edge test. A returning cycle must pass all these tests forever. The prior excursion bound also implies width <=d+2 for a purported cycle, so this is a finite closure justified by the paper reduction, not an arbitrary cap limit.

    minimum width d    entrance states   distinct visited   maximum visited along one start
    3                   4,697            5,858              13
    4                   9,416           10,980              15
    5                   8,107            9,479              12

Every candidate exits the necessary recurrent core or drops below its supposed minimum. No candidate repeats. A cycle would contradict the exhaustive checks in its own minimum-width case.

**Conclusion:** There is no indefinitely persistent true-center suffix with this fixed FGFF calendar and this exact A schedule (including phase rotations). In particular the previously constructed stationary 53-pair exterior cannot be completed by any finite center-relative suffix that maintains the same separated Opp9 gap forever. This is an all-period, all-initial-width exclusion of that architecture, not a proof of a palindrome for every integer.

## 4. Verification scope and next constructive gate

Executed dependency-free Python 3 audit: the above graph closures, 22,220 exact minimum-width entrances, and 25,082 distinct literal decimal reverse-add regressions glued to the genuine stationary exterior. The literal checks compare the complete folded word, true center, and both nonpalindromic rows. The regression checks are not the all-time argument. The all-time argument is the projection, min-plus induction, and exhaustive cycle exclusion; the computational part is not independently Lean-kernel checked.

Next route: abandon fixed FGFF/A persistent-gap renewal. Investigate genuine port switching or contact between nonconstant migrating packets with autonomous exterior evolution; the current obstruction does not apply if a separated gap is destroyed and regenerated or its schedule changes. Do not continue enumerating larger center caps or longer periods for this excluded architecture.

No existence proof. Lean 4.19/lake absent from the execution runtime; no new Lean source or claimed kernel verification. No Work or Codex.
