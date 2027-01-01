# DBB balanced Opp9 gap: width-uniform physical returns and head restrictions

2027-01-01 UTC. Original decimal reverse-and-add only. **Paper argument with executed exact arithmetic audit; not Lean-kernel verified and not a Lychrel existence proof.** This continues the variable B/C rigidity checkpoint and its unresolved D=GFF pivot. Let B=GF, D=GFF and U=DBB=GFFGFGF (seven ordinary steps, three growths).

## 1. Two physical nondepleting seven-clock families

In exterior-to-center folded pair-sum coordinates put

    Q0(M) = [13,0,9,14,18,0,0,6,4] ++ 9^(M+1) ++ [14,4]
    Q9(M) = [13,9,11,18,0,0,6,4] ++ 9^(M+1) ++ [14,4]

with M>=3, initially even decimal width. Realize each as a finite positive integer: split each q into high max(0,q-9) and low q-high, concatenate the high digits and reversed low digits. The leading digit is 4, trailing 9, so the starting number is nonpalindromic.

Both families have the SAME true clock U, not a clock assigned independently of the head. Their exact outputs are odd rows with true raw center 10 (actual digit 5):

    Q0'(M) = [13,0,11,9,3,10,5,13,5,4] ++ 9^(M+1) ++ [14,9]
    Q9'(M) = [13,9,14,2,0,7,13,5,4] ++ 9^(M+1) ++ [14,9].

The complete seven-step table, including both left prefixes, common suffix, and true terminal, is in dbb_audit.py. Its resource ledger (fronts in fixed ordinary folded coordinates) is:

    t   growths   dx_left  dx_right  gap length   raw center
    0      0         0        0       M+1          even
    1      1         1        0       M            8
    2      1         0        1       M+2          16
    3      1         0        1       M+2          14
    4      2         1        1       M+1          even
    5      2         0        1       M+2          even
    6      3         1        1       M+1          14
    7      3         1        1       M+1          10

Both facing tips return to their exact initial coefficients 4 and14. Both heads return to their exact first TWO coefficients. The left stack performs two single pops and the right stack one single pop; net displacement of both fronts is +1. True folded width grows by one pair (even to odd, three growths). Thus the stock is not depleted, including actual finite center behavior, for this macro. It is not a whole-word or full head-state return.

### Width-uniform proof

At every source clock take the same fixed ordinary cut i=len(initial left prefix)+2 (zero-based). With M=3 the two adjacent cells at the cut are 9 and the complete cut carries are l=e, h=1-e and pending high digit d=9e on G, with

    e = 0,1,0,0,1,0,1.

The exact original two-pass normalization and true terminal calculation in the script check these 14 full-port cases, the table, and the true leading carry. Inserting a nine at such a cut leaves both carries unchanged: 9+l and 9+h give the same outgoing l,h, with respective digits 9(1-e) and9e. On F their sum is9. On G the preceding high digit is9e, so the new output is9 and the next column's pending high digit is unchanged. Thus all other output columns and the true center are unaffected, apart from insertion at the same cut. Induction on M gives the displayed seven-step identities for ALL M>=3, not only the tested range. Each source row contains adjacent nines with those exact opposite carries. Their emitted low and high mirrored digits are unequal (0 and9), using the previous stock nine on G. Every successor row is therefore nonpalindromic. Initial positivity and nonpalindromicity follow from the explicit decimal split. Independent direct integer n+reverse(n) replay of M=3..100 in both families passed 196 seeds, 1372 transitions, 1568 nonpalindromic rows.

The construction was obtained by exact temporal port composition from the two returning heads to the complete Opp9 port, inverse halo matching to impose initial/final normalized tip4 and left displacement1, and exact right terminal closure imposing right displacement1 and complementary tip4. No fixed spatial cap was used as an all-time assumption.

## 2. Necessary recurrent head for indefinite DBB (arbitrary width and nonperiodic head states)

For each fixed ordinary prefix of length k, compute the exact first k output pairs for each of the two possible high inlet bits at its inner cut on every clock. Retain only the actual outer g. This overapproximates actual trajectories because the bits can be chosen independently; it does not assert realizability of every path. Compose seven steps. The number of ordinary pairs tends to infinity along every positive orbit, so a sufficiently late tail always has k ordinary pairs.

The full head2 graph on 342 states has 320 edges and a unique cyclic SCC, namely {(13,0),(13,9)}, with all four edges. Every infinite path eventually stays in a cyclic SCC. Extend just these recurrent states by an arbitrary ordinary third pair and repeat; then repeat for the fourth pair. Exact exhaustive results, reproduced by dbb_audit.py:

    prefix length    states   edges   cyclic SCC sizes
        2             342      320        [2]
        3              38       88        [1,2]
        4              57       96        [6]

The head3 live states are (13,0,9),(13,9,9),(13,9,11). The head4 live states are exactly

    (13,9,9,a)  a in {9,11,12,13}
    (13,9,11,a) a in {14,15}.

**Consequently every genuine indefinitely repeated DBB calendar eventually has head (13,9), not (13,0).** The head4 restriction is necessary independent of the center, width, gap displacement and stack recurrence. The two physical witnesses above have only a head2 return, and their outputs fail the recurrent head3 requirement. They cannot be iterated by fiat. Neither witness has been claimed to be a Lychrel seed.

## 3. No one- or two-macro stationary growing prefix

This is a separate arbitrary-width rank, not a bounded spatial cap search. Across T=7 or14 clocks carry the complete temporal cut vector (l_t,h_t,d_t) where d is the pending high digit on G, zero on F. The exact original ordinary-column transition is

    lo,u = divmod(q_t+l_t,10)
    h,v  = divmod(q_t+b_t,10)   (h must equal the given incoming h_t)
    q_(t+1) = u+(d_t if g_t else v)
    next cut = (lo,b_t,v if g_t else 0).

At the exterior cut take (0,g_t,g_t). For the specified returning two-column head enforce its coefficients at both endpoints, and at clock7 for T=14. Thereafter require each processed ordinary coefficient to return to its initial value after the full T clocks. These are precisely the constraints on the common folded prefix of two actual macro-boundary rows, allowing arbitrary interior intermediate coefficients and arbitrary high carries. Explore all such cut states and compute the longest path from the post-head cut. Every graph is acyclic. Counts and rank:

    T   second pair at endpoints/mid     initial   states   edges   max extra columns
    7   0                                    8        16       8         1
    7   9                                   12        52      40         3
    14  0 / 0                               64       128      64         1
    14  0 / 9                              128       128       0         0
    14  9 / 0                              128       128       0         0
    14  9 / 9                              144      2816    2672         4

Thus on an indefinitely repeated DBB tail, where the head is eventually (13,9), the common folded prefix between macro rows is at most 5 ordinary pairs after one macro, or 6 after two. The claim holds whenever the initial row has enough ordinary pairs for the putative longer common prefix. It follows by reading the actual column history as a path in this finite rank graph; arbitrary spatial width is allowed.

In particular an expanding fixed one- or two-phase stock whose returning common prefix becomes arbitrarily long (for example a growing homogeneous stock or fixed periodic word after a stationary cap) cannot work with this calendar. A translating/phase-changing stock which returns only after a longer period, or a genuinely nonperiodic prefix, is NOT ruled out. The latter is a plausible nonlinear route: use the six necessary head4 states, and require the tip-reset macro to move through them rather than merely restoring head2. A wider fixed cap with head2 equality would not address the mismatch.

## Reproduction and limitations

Run python3 dbb_audit.py (standard library only). Executed output ended DBB_AUDIT_PASS. Paper proof of width-uniform insertion and graph coverage above; no Lean 4.19 kernel or official checker available in this runtime. No Work/Codex, changed definitions, sorry/admit/native_decide. Repository README still reports P196 unresolved, as do current public mathematical references. No verified existence proof was found.