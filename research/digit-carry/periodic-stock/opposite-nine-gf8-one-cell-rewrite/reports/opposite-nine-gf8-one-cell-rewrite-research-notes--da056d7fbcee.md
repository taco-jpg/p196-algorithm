# Exact GF8 moving one-cell rewrite quotient

2027-01-01 Pacific. Computer-assisted paper reduction and executed C++17 closure, not Lean kernel verification or an existence proof. Read the original Opp9 stack head budget README/recovery.py and the subsequent GF8 determinization checkpoint (43cd5f2d55c54fbf8599a520952abf1d6f917f63); checked subsequent repository commits. This extends the latter in a nonlinear direction, not a generic cap scan.

## Definition and complete quotient

Let W=(GF)^4. At each macro boundary factor the physical ordinary folded word as w s where w is nonempty and s has exactly one coefficient. Require that the next ordinary word be w a b s', i.e. preserve only w, not s, and absorb two arbitrary output coefficients into the protected prefix. The center is allowed to change. This is a moving, writable one-cell buffer with stock growth two pairs per macro; no constraint on the length or content of w. Width grows by four actual decimal digits per macro.

For a cut, use eight temporal triples (l,h,d) with the same meaning and exact local equations as the previous determinization checkpoint. Starting at the physical root, retain every labelled edge that outputs its input ordinary coefficient after W. For each q in 0..18 (positive at the root), for each clock choose high inlet H in {0,1}, require floor((q+H)/10)=h, set L,a=divmod(q+l,10), h,b=divmod(q+H,10), emit a+d on G or a+b on F, and pass (L,H,b on G or 0 on F). Iterate over the eight clocks. Exactly the previous 244785 spatial port tuples and 20886 reachable determinized subsets D(w) are recovered. Since every row width is nondecreasing, the retained prefix exists at all physical clocks. Induction on w proves that D(w) contains exactly the possible port tuples from that word, with no bound on its length.

At every tuple in D(w), process the real suffix s and true center using the full carry equations. The initial low inlet is l; compute low digits and carries over the suffix. At even width the terminal high inlet equals the final low carry; at odd width use divmod(c+lowcarry,10), where c=2*actual middle digit. Traverse the suffix backwards and reject unless its outgoing high carry equals h. On G, use d as the preceding high digit, and either form a new actual middle digit (even source) or append the true new ordinary pair (odd source). On F, retain parity and update the actual middle. After eight clocks the terminal has three ordinary coefficients a,b,s' and center c'. This step accepts a prefix path if and only if the path represents the original physical W clocks and the chosen one-cell suffix and center. Canonical decimal realization of an initial folded row: high digit min(q,9), low digit q-high; read high digits, actual center if any, reversed low digits. The leading coefficient is positive.

The class is (D(w),s,c). Its accepted terminal result (a,b,s',c') is unique: the physical carry equations have a unique solution for a fixed initial folded word and true center; the implementation independently checks any duplicate class output agrees. Transition to (D(wab),s',c'), provided that class is also accepting. Here D(wab) is exactly the deterministic transition for the two emitted letters. Every physical return yields one such edge; conversely each valid class is attainable by a real w and every edge acts on every word represented by its source. This prevents spurious splicing of incompatible temporal carry paths. The finite quotient imposes no stationarity on the writable cell or center.

## Exact closure result

Run g++ -O3 -std=c++17 rewrite.cpp -o rewrite && ./rewrite 1. Executed:

    PORTS 244785
    SUBSETS 20886
    ACCEPTING PORT TAILS 212266
    VALID 212897
    EDGES 1297
    MAX EDGES 2

The outdegree is at most one. Traversing every edge-source until it reaches a sink or an already classified vertex, with a separate path-local cycle detector, finds no cycle and longest edge path two. An accepting class already supplies one physical macro, so three consecutive macros are possible, but **four consecutive returns are impossible for this one-cell moving rewrite invariant, at arbitrary initial width**. This excludes an all-time one-cell rewrite renewal even with a nonlinear moving cell, changing center, and arbitrary growing protected prefix. It does not exclude wider rewrite windows, calendars other than W, or nonmonotone rewriting.

## Sharp genuine witness

Take the initial folded prefix

    17,8,17,13,2,9,11,10,4,2,15,5,8,14,5,13,17,9,14,7,12,2,15,11,11,6,14,16,14,11,9,9,17,7,7,17,3,9,15,12,4,6,7,9,17,13,6,6,8,8,16,10,0,1,9,9,5,1,4,4,12,13

followed by s=8 and actual middle digit 9. Canonical realization:

    9899299942958959999792999699999997793999467999668899019951449989043000000001700004800003600800800257502260305084050060012004808

Exact original decimal replay (all 24 transitions, all 25 rows nonpalindromic):

    t     width   newly produced suffix   actual center
    0       127    8                      9
    8       131    17,18,13               2
    16      135    13,9,12                5
    24      139    1,12,3                 7

At each return the first two output suffix coefficients become protected, the third becomes the writable cell. The previously protected prefix is unchanged. Thus the writable cell actually changes 8->13->12->3 and the center changes 9->2->5->7. The witness saturates the bound.

## Remaining gate

The two-cell variant was attempted but timed out after recovering the same complete prefix graph; no conclusion for two cells. A wider rewrite window, a nonmonotone prefix, or a genuine different-calendar contact renewal remains open. No Lean executable was available; this result is a paper reduction plus exact finite-state computation and original integer replay. No forbidden proof shortcuts, changed definitions, Work or Codex. No claim of existence.
