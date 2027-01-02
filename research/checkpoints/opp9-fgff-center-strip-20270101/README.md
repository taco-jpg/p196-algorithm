# FGFF center-relative return: arbitrary-width 24-clock obstruction

2027-01-01 Pacific. Continuation of opp9-stack-head-budget-20261231 and opp9-fgff-periodic-exterior-20270101. Exact mathematical reduction to five finite bit-vector queries, all executed UNSAT. Solver results are not independently checked certificates and no Lean kernel result is claimed.

## Scope

Fix the actual stationary 12-clock exterior port sequence A=010010101101 and repeated physical calendar FGFF from the previous checkpoint. Its three phase rotations are equivalent for an indefinitely periodic orbit. Require the opposite gap to survive and the center-relative raw suffix (including true center parity and value) to return after 24 clocks. This is the specific sufficient existence architecture of that checkpoint, not a claim about general Opp9 trajectories or higher periods.

Let q_t be the ordinary exterior-to-center folded word of the terminal block to the right of a cut in the gap; the odd center c_t is twice the actual middle digit. There are six G clocks per 24; hence exactly three extra folded pairs, regardless of initial parity. A center-relative return is exactly

    q_24 = 9^3 ++ q_0, c_24 = c_0.

At every clock the boundary ascending carry is a=A[t mod 12], outgoing descending carry is 1-a, and the preceding descending digit at a growth clock is 9a. This last digit follows from the opposite ports of the preceding nine cell; it is not chosen independently.

## Paper reduction

For an ordinary cell x with ascending incoming l and descending incoming h, write

    (l', X) = divmod(x+l, 10)
    (h', Y) = divmod(x+h, 10).

The exact F output is X_i+Y_i; the exact G output is X_i+Y_(i-1), with the preceding gap digit for i=0. At an even center, descending incoming carry equals final ascending carry. At an odd center, divide c+l by 10 for the descending carry and center digit C. At G an even center becomes raw center 2Y_last, and an odd center adds the last pair C+Y_last and loses its center. At F an odd center becomes 2C. These are precisely the original folded transition formulas in recovery.py, with the exterior cut in place of the true outer endpoint.

A leading nine in the terminal block is invariant whenever the cut has opposite ports. More generally a run of leading nines transmits both carries unchanged, so the output run is preserved at either F or G. Consequently prepending nine cells gives an exact padding operation for the entire trajectory and return. Conversely any initial leading run of nines may be removed from a returning terminal block by moving the cut to its end; those cells remain nines at every clock. The preceding digit at G is still 9a. Thus it suffices to examine a minimal suffix that is empty or starts at a nonnine.

Suppose a minimal suffix has K>=4 pairs initially. Its first nonnine index j_t lies in 0..3 at every phase. Initially j_0=0, and the return implies j_24=3. A run of four leading nines, if it ever appears, cannot subsequently disappear, so it cannot occur on this trajectory. The category of the first nonnine is forced: it is below 9 iff a=1, above 9 iff a=0, since such a cell resets the descending carry to its category.

At F, all preceding nines remain, hence j_(t+1)>=j_t. At G, the first nonnine at j emits a low digit x+1 and receives preceding high digit 9 when x<9; if x>9 it emits x-10 and receives preceding high digit 0. The output at j is therefore x+10 or x-10, still nonnine. Thus j_(t+1)=j_t at G. This gives an exact three-cell retreat budget, paid entirely by the 18 flats. No assumption about local multi-pop sizes is made.

## Arbitrary-width strip relaxation

For K>=7, project each actual physical row to its first seven pairs. All seven exist since the pair count never decreases. Apply the same carry and temporal constraints to these seven positions, but discard the true center and allow the descending incoming carry into the last position to be an arbitrary bit at each clock. This is a relaxation, not a choice of a physical orbit. The return requires the first three output coefficients to be nine and the next four to equal the first four initial coefficients. Impose the j_t constraints above. Every actual return of arbitrary initial K>=7 maps to a satisfying assignment of this fixed 7-column, 24-clock strip. The constraints are independent of total width.

For K=6 use the exact center model and the same j_t constraints; for K<=5 (including empty minimal suffix) pad with leading nines to K=5 and use the exact unrestricted center model. Both initial parities are checked in each center case. This partitions all finite widths, rather than performing a generic finite cap scan.

## Executed computations

The source audit.py consolidates the three exact QF_BV query variants used in the run. Each coefficient uses five unsigned bits; every physical sum is <=19 for normalization and <=18 for emitted-pair addition, so no arithmetic wrap is possible. Carry bits are Boolean, center parity is explicit, and the center is constrained to even raw values <=18. The strip drops the center equations only; the other two modes keep them.

Replayed each required query individually with a 30000 ms timeout after exploratory parallel runs:

    python3 audit.py strip 7 0 30000     # unsat
    python3 audit.py front 6 0 30000     # unsat
    python3 audit.py front 6 1 30000     # unsat
    python3 audit.py center 5 0 30000    # unsat
    python3 audit.py center 5 1 30000    # unsat

The strip parity argument is unused, so one query covers both parities. The unrestricted center queries include all leading nine patterns. The smaller relaxed strips of widths 4,5,6 returned SAT in exploratory runs, while width 7 returned UNSAT twice; such strip SAT results are not actual seeds. Additional larger width queries were unnecessary after the arbitrary-width reduction.

Subject to the executed solver results, there is no finite center-relative 24-clock return for this specific exterior. The reduction is exact paper mathematics; UNSAT answers were executed with libz3.so.4 but no proof trace was independently checked. There is no Lean kernel verification in this environment (Lean/lake absent). No original definitions changed, no Work or Codex. Serotine join returned AGENT_LIMIT.

## Remaining constructive gate

The 12-clock stationary exterior itself remains valid. Its center-relative closure must use at least 48 physical clocks (or no finite temporal period), since 12 clocks have odd total growth and cannot restore parity. A higher-period suffix, a different autonomous exterior calendar, or nonlinear contact renewal is not excluded. There is no verified all-time finite seed.
