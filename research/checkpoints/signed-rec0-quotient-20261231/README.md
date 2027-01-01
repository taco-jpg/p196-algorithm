# Signed rec0 centre quotient — 2026-12-31

**PAPER ARGUMENT using existing checked lifting and safety; COMPUTED finite evidence; no decimal Lychrel witness.** No new Lean compilation is claimed.

## Direct construction criterion

Use the original `P8UniversalPump.wordStep` F and `template 0 q C` P(q,C), with the existing 39-coefficient cap B and 20-coefficient tile W. C is symmetric, bounded by 18, and has even true midpoint when its length is odd.

Compute the complete eight-step reference trajectory at reserve 2. Require the actual one-tile phase-correct guard at every row including endpoints. Strip the maximum k complete phase-zero tiles on each side of the terminal word, leaving residual D. Then

    F^8(P(2,C)) = P(k,D), k >= 1, delta = k-2 >= -1.
    len(D) = len(C) + 4 - 40 delta.

The length equation follows from the actual alternating clock (four overflows) and two copies of each 20-column tile. The prior off-build checked `rec0-rotation/Result3.md` gives RawShield 2 8, and Result4 gives the cap-free aligned recurrence. Each individual reference edge can also be checked directly by the active `P8ReturnReachability.TraceCheck.run`, with no assumption about unseen centres.

By `P8ReturnReachability.trace_finite_lift` and `P8SharpShield.template_add_iff`, the reference edge lifts exactly to every q=2+a:

    F^8(P(2+a,C)) = P(k+a,D).

The intermediate rows remain protected. In particular, a negative individual reserve increment is permitted, in contrast to a chain requiring nonnegative gains at every link.

If a finite cycle of m>0 residual centres closes with exactly its initial C, summing length equations gives 4m=40 sum(delta). Thus 10 divides m and the total gain e=m/10>0. Starting with reserve q=2+m is sufficient because each delta >= -1; every macro source reserve stays >=2. Compose the exact lifted edges and all the row guards. This gives the literal ordinary return F^(8m)(P(q,C))=P(q+e,C), with the complete TraceShield. The existing checked `P8ReturnReachability.trace_return_lychrel` (or TraceCheck.checked_certificate once the executable check passes) then proves a positive ordinary decimal Lychrel seed. Every intermediate ordinary time is covered. A bounded forward trajectory of primitive centres would also suffice by finiteness, but none has been established.

## Positive-gain fixture

Let A be W with its zero-based coefficient 2 changed from 1 to 10. Let C=A ++ [8] ++ reverse(A). Exact computation gives

    F^8(P(2,C)) = P(3,[17,9,10,9,17]).

Gain +1, length 41 -> 5, actual midpoint and complete carries checked. The independent integer engine and full coefficient engine checked all intermediate phase guards and ordinary nonpalindromicity at reserves 2, 3, 8. The proposed PositiveEdge.lean.in is uncompiled and deliberately outside the active Lean tree. This is a one-edge gain, not a cycle, and may merely reveal buried tiles.

## Completed computation and limitations

- Direct outer-plus-true-centre observation invariant search: retain p outer coefficients, c innermost noncentral coefficients, parity and actual midpoint, with at least 3 unknown coefficients between windows. Enumerate both outer high inlet and centre low inlet bits and one extra centre-side coefficient to account for overflow shift. Backward closure of observations compatible with a next palindrome exhausts every tested graph: (1,1) 3762 states; (2,1),(1,2) 71478 each; (2,2),(3,1) 1358082 each; (3,2),(2,3) 25803558 each. No actual orbit conclusion or DFA state bound.
- Signed quotient: 300 starts x 100 epochs, 30,000 exact macro edges, no cycle or positive gain. Maximum prefix match 98.
- Targeted one/multi-cell perturbations of the first tile: 37,250 tested, 694 positive transitions (+1/+2/+3/+4 counts 238/227/199/30). 566 distinct targets. Their continuations (120 macro epochs each, 67,920 edges) have no repeated positive gain or cycle, net gains -11 to -10. Finite evidence only.
- Independent Python big-integer controls: 605 symmetric centre fixtures x reserves 2,3,8 x nine rows = 16,335 complete phase-guard rows, all original integer steps, exact word equalities, physical centre and nonpalindromicity pass. This is validation of controls, not the entire C++ census.
- Compact QF_BV cap-free recurrence with exact low/high carries, markers and whole-centre closing equality: Z3 accepted the planted positive edge and rejected a mutated target. Ten eight-step edges (nine zero gains, last +1), initial centre length 26, 24,340 SMT variables, 53,162 lines, 12-second configured timeout: UNKNOWN. Not UNSAT. No returned centre.

The next direct target is a cycle of the greedy signed quotient or a bounded forward-invariant centre family, not another isolated gain. A genuine cycle must regenerate material after the initial supply is consumed. No assertion of decimal Lychrel existence or of the 196 conjecture is made. Sources: lean/P196/P8UniversalPump/Data.lean; lean/P196/P8ReturnReachability/{Trace,Check}.lean; research/checkpoints/rec0-rotation/{Result3,Result4}.md.
