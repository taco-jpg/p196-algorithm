# Reflected periodic bulk: exact spatial carry transfer

2026-12-31 Pacific, Serotine researcher 1007. **Unverified research checkpoint, not an existence theorem.** No Lean 4.19 runtime was available; no new checked endpoint or axiom audit is asserted.

## Constructive criterion

Use the original `Lychrel196.step n = n + reverse10 n`, `orbit`, and `IsLychrel` (time zero included) from foundational blob 8a865176625283648a8a20dd2411ed77670eb0a2. At folded depth j, paired digit sum s, low-side carry a, high-side carry b, and actual output digits x,y obey

    s_j + a_j = x_j + 10 a_(j+1)
    s_j + b_j = y_j + 10 b_(j-1)
    s'_j = x_j + y_(j-g)

where g is the actual width growth, a_0=0, b_(-1)=g, y_(-1)=1 on growth clocks; 0<=s<=18, a,b∈{0,1}, x,y∈{0,...,9}. The first folded sum must remain positive. Fix temporal period T and binary calendar g_t with positive total G. The spatial transfer port at cut j consists of all temporal a_(t,j), b_(t,j-1), and y_(t,j-1) at growth clocks. Enumerate each column by initial s and temporal b choices, requiring s_T=s_0 and exact digit/carry equations. Edges have a safety mask of clocks x!=paired y. Union the safety masks along the path. This is finite-state reachability over arbitrary cap widths, not an orbit-length cutoff.

A primitive p-periodic bulk containing a non-9 in each phase has unique cyclic carries in both directions. If the ring starts with reflection axis r, its x and y are reflected about r, and its next ring has axis r+g. A T-clock return to the same spatial word therefore gives axes r and r+G; composition gives translation G, hence p divides G.

If a true outer path reaches a temporally periodic reflected bulk, choose sufficiently large finite decimal length L0 with L0-1 congruent to the initial global reflection axis mod p. For an odd L0 the center sum must be even. As L_t increases by actual growth flags, reflection preserves the actual center ports: even width 2h needs a_h=b_(h-1); odd 2h+1 needs a_h=b_h. For even-to-odd growth, the new central digit is y_(h-1), with reflected continuation x_h=y_(h-1), so its folded sum is exactly 2*y_(h-1). Every safety witness is in the cap or a fixed full bulk cell and can be placed strictly outside the center by choosing sufficient initial width; width never decreases. The initial folded row is realizable by genuine decimal digits, and taking its first successor as seed handles time zero. This would give an all-time proof by induction if a path with full safety were found. No such path has been found.

## Computation and results

- T=12 GFFF: independent Python and C++ forward graph exhaust 136,652 reachable states; neither intrinsic-safe period-three reflected ring (0,15,15), (3,3,18), nor the other qualifying reflected goals, is reachable.
- Periods 2–12: all 73 positive-first-column calendars exhausted (including cap-contributed safety), no physical reflected-bulk certificate. This model excludes bulk phases identically 9.
- T=24 GFFF repeated six times: six intrinsically safe target ports. Reverse graph exhausted 127,896 states, no meet with forward graph (269,776 discovered). This is an all-width obstruction only for these target ports.
- Periods 13–16: 229 calendars, restricted to intrinsically safe reflected bulk. 210 have no target ports; 18 exhaust; remaining T14 calendar 00001110000111 initially bounded, then independently retried and forward-exhausted 182,836 states with no meet (41,448 reverse states discovered). Does not exclude partial-bulk-safety caps for these longer periods.
- Nonreflected nonconstant bulk with even G, primitive p dividing G/2 (so center frame can return in the same period), periods 2–12: 72 calendars have no qualifying ring; T12 alternating has 198 target ports but forward graph exhausts 640 states without a reachable port. No independent-center search is claimed.
- Direct arithmetic reproduction of the base MultiwallRecharge phase0 through t139 agrees with the reported high/zero stock endpoint; no new arbitrary-width proof.

Reverse graph formulas: in a nongrowth clock, with outgoing a', incoming b, and next sum s', incoming a=(s'-b) mod 2; enumerate outgoing b' and set 2s=s'-a-b+10(a'+b'), checking bounds and both carries. In growth, outgoing digit y determines s=y-b+10b'; enumerate b',a and compute required previous digit yprev=s'-x. Each backward edge is the inverse of a forward edge.

Next direction: independent moving center with nonreflected bulk; in center-indexed frame k the actual transition is x_k+y_k on nongrowth, x_(k-1)+y_k on even-to-odd growth (x_(-1)=y_0), and x_k+y_(k+1) on odd-to-even growth. The last case needs a delayed y-port. The reflected-bulk scan is not an obstruction to arbitrary periodic or variable-time physical return. Prioritize a positive finite witness, not further obstruction counts.

Full local reproducibility archive `p196-reflected-periodic-bulk.zip` SHA256 9d18a2103a7757c3bd8cee5258c30d2624500ce857614a9528c7193d7e1638b6 contains all actual source files and logs; the archive was produced in the research chat runtime. This repository checkpoint records the paper construction, exact scope, and findings. No kernel verification is claimed.
