# Variable B/C language rigidity and Opp9 gap budget

2027-01-01 UTC. Original decimal reverse-and-add only. Exact finite arithmetic certificate and paper deductions; no Lean kernel verification or all-time seed claim. Extends ../opp9-asymmetric-cbb-20270101/README.md without increasing the searched spatial cap. We classify every infinite word in the clock language B=GF, C=GFFF, including nonperiodic switching, and then remove two of the three head-level return words using the actual third ordinary column.

## 1. Complete recurrent head language

Once the actual decimal width is at least six, the first three folded pairs are ordinary on every later clock. For the first two coefficients (p,r), 1<=p<=18, 0<=r<=18, let b be the high incoming carry at r and c=(r+b)//10. The actual g=(p+c)//10 and the exact first two outputs are

    F: (2p+c, (r+p//10)%10+(r+b)%10)
    G: (p%10+1, (r+p//10)%10+(p+c)%10).

Use both possible b independently as a relaxation; every actual orbit is included. Compose these edges for B or C. The supplied bc_language.py checks the entire 342-state head graph (576 labelled edges), via mutual reachability, without external packages. Its only cyclic SCCs have sizes 1,4,5,8. The only one supporting both B and C is

    (10,16),(10,17),(11,9),(14,12),(14,13),(14,18),(16,9),(16,11).

All its edges, grouped by source:

    (11,9)  -C-> (16,9),(16,11)
    (16,9)  -B-> (14,12),(14,13)
    (16,11) -B-> (14,18)
    (14,12) -B-> (10,16),(10,17)
    (14,13) -B-> (11,9)
    (14,18) -B-> (11,9)
    (10,16) -C-> (11,9)
    (10,17) -C-> (14,18).

Every infinite B/C path eventually stays in a cyclic SCC: SCC transitions cannot recur. If infinitely many B and C occur, this mixed SCC is necessary. Deleting (11,9) leaves a DAG. Every first return to (11,9) therefore reads precisely one of CBB, CBBC, CBBCB (the latter two are not a priori periodic assumptions; any order of the three return words would be allowed by head2).

## 2. Actual third column eliminates both new return words

For each candidate clock word with T clocks, propagate the exact temporal cut ports (l_t,h_t,d_t) for all t<T, where d is the pending high digit on G and zero on F. At the exterior cut the ports are (0,g_t,g_t). For a candidate coefficient a_t at the cut, choose actual next high inlet b_t with (a_t+b_t)//10=h_t, and use

    l'_t=(a_t+l_t)//10
    u_t=(a_t+l_t)%10
    v_t=(a_t+b_t)%10
    a_(t+1)=u_t+(d_t if g_t else v_t)
    h'_t=b_t
    d'_t=v_t if g_t else 0.

Process the first two columns requiring initial=final a=11,9 respectively. Then allow every a_0=0..18 in the third column, with NO endpoint restriction. The exact results:

    CBB   : 6 initial temporal cut states; 238-state reachable closure
            (256 edges), none with all layers opposite.
    CBBC  : 4 initial temporal cut states; zero third-column edges.
    CBBCB : 8 initial temporal cut states; zero third-column edges.

The latter two return words are impossible in ANY actual row of width >=6, independent of its center, gap, stock, or later clocks. This is an arithmetic proof by complete local case distinction, not a failure to find sufficiently long caps. In particular we do not require the third coefficient to return.

**Theorem:** every genuine infinite positive decimal orbit whose clock tail is in {B,C}^omega has an eventually periodic clock tail, either B^omega, C^omega, or (CBB)^omega up to a finite prefix/rotation. Proof: if one block occurs finitely often the other eventually repeats; otherwise the mixed SCC and first-return argument apply, and the exact third-column exclusion leaves only CBB. No arbitrary choice of high bits or finite starting width was asserted sufficient.

## 3. Opp9 implication: no wide permanent variable B/C gap

Under the previous genuine persistent Opp9 gap hypotheses, its left front advances by one at G and does not advance at F; its right front stays on G and does not retreat at F. Consequently its length M decreases exactly one on G and increases by a nonnegative amount on F. If an actual CBB return starts with M>=4 and the gap persists throughout, the last initial nine at position x+M stays between its two fronts on all eight source clocks: there are only three G. At its fixed ordinary cut the low/high carries are opposite at all eight clocks. This contradicts the exact CBB temporal cut closure above.

Thus along a persistent gap on an infinite mixed B/C clock tail, after reaching the recurrent SCC every CBB boundary has M<=3. At intermediate clocks its width cannot exceed the next boundary value plus the number of remaining growths (F never reduces the width), so M<=6. In particular a persistent gap with unbounded width or eventual width>=4 is impossible for this entire nonperiodic B/C language. This does NOT exclude moving gaps of width<=6, contact regeneration that changes the tracked gap, other calendar alphabets, or pure B/C tails.

## 4. Pivot: two-flat recovery and nonlinear contact

The natural replacement D=GFF permits new head-level returns. Direct head arithmetic admits the word DBB from (13,0) and (13,9) back to the same head; at the third column the exact temporal port counts are respectively 8 initial states/44 unrestricted next edges and 12/124. These are necessary local witnesses, not a finite complete orbit or a recurrent gap. The full arbitrary-width closure for DBB (13,0) did not complete within the execution limit; no inference of feasibility or infeasibility from that timeout. A variable C/B/D calendar, or nonlinear contact that transfers protection among gaps instead of preserving a shared fixed cut, is therefore the next constructive gate. In particular do not enlarge fixed CBB caps: all such mixed B/C calendars have now reduced to literal CBB, and wide persistent Opp9 gaps are ruled out.

Exact source and arithmetic audit are preserved here. No Lean 4.19/lean4checker executable in this runtime. No Work/Codex. Current repository README and public references still report decimal existence open.
