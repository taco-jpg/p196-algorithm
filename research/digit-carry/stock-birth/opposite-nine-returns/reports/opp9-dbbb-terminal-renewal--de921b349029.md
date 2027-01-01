# DBBB exact terminal renewal with nondepleting Opp9 stock

2027-01-01 Pacific. Paper deductions and executed exact integer and port arithmetic. **Not a Lean kernel certificate or an all-time decimal Lychrel proof.** Parent: ../opp9-dbb-balanced-return-20270101/HEAD4_RETURN.md. The previous seven-clock macro restored the two tips but not its actual terminal; we instead seek return of the entire finite terminal stock using ordered pops. Original decimal reverse-and-add only.

## 1. Exact centered return

Let B=GF, D=GFF, W=BBBD=GFGFGFGFF, four genuine growths in nine clocks. In exterior-to-center ordinary folded coordinates the terminal suffix R=(4,9,11) has even true width initially. With a sufficiently long adjacent opposite-port nine stock its exact suffix history, trimmed at the first nonnine on the center-facing flank, is:

    t   suffix          raw center    right-front displacement
    0   4,9,11          even          0
    1   14,14,1         4             0
    2   3               8             2
    3   13,11           even          2
    4   7,4             even          2
    5   17,11           8             2
    6   15,3            18            2
    7   5,9,12          even          2
    8   12,9,5          even          2
    9   4,9,11          even          2

The key is an ordered double-pop of 14,14 in the first flat, not an independently selected cap. The left incoming low carry across the nine stock is E=(1,0,1,0,1,0,0,1,0) at the nine source clocks; the high carry is 1-E. The four growths add exactly two ordinary pairs; the two right pops consume exactly two. The terminal returns in full, including its actual parity. This local return was discovered from forward successors of the previously realized DBB terminal under the necessary first-two-coefficient head recurrence. We make no completeness claim for the exploratory rooted search.

## 2. Two genuine finite families with full terminal return

For any M>=3 the following are exact all-parameter identities under the actual nine ordinary reverse-add operations, starting with even decimal width:

    P0 = (17,9,7,7,9,14,9,9)
    O0 = (18,6,16,3,12,9,9,14)
    P1 = (17,1,7,7,9,9,14,9)
    O1 = (17,0,13,12,17,1,3,14)

    P0 ++ 9^M ++ R  ->  O0 ++ 9^(M+2) ++ R
    P1 ++ 9^M ++ R  ->  O1 ++ 9^(M+2) ++ R

All displayed rows have real true terminals; neither clock nor incoming bits are imposed independently. Obtain an actual decimal integer by splitting each ordinary coefficient x into high digit max(0,x-9) and low digit x-high and concatenating the high digits and reversed low digits. The leading/trailing digits are 8 and9, so the seed itself is positive and nonpalindromic.

The first family has left drift +2, right drift +2, no gap depletion. The second has left drift +1, right drift +2, so the actual maximal gap grows by ONE pair, not two (one nine was initially included in P1). For both, the facing tips return to exactly 14,4, the entire terminal R returns, and folded width grows by two. The second family returns leading coefficient17 while its second changes 1->0. The first changes head (17,9)->(18,6).

Synthesis used the exact temporal port equations of the original folded transducer, with the target E from the centered double-pop return, inverse last columns prescribing initial tip14 and final tip14 at displacement one/two, then ordinary unrestricted spatial port composition to the genuine exterior. These are constructive witness paths, not a fixed-width impossibility scan. The published checker independently establishes their arithmetic, without trusting the synthesis.

Proof of uniformity: at M=3, fixed cut i=9 (zero-based between columns8 and9) has two adjacent source nines and the exact port (E[t],1-E[t],9*E[t] on G) on every clock for both families. Inserting one more nine there is a literal full-port loop: both carry bits pass unchanged, on F the normalized digits sum to9, and on G the incoming pending digit equals the emitted high digit 9*E[t]. Therefore insertion changes neither the genuine leading carry nor true terminal, and the output contains the same additional nine at the same cut. Induct on M and through the nine steps. The interior stock emits unequal mirrored digits0,9 in every step, proving all output rows nonpalindromic. Executed checker independently replays 196 concrete decimal seeds, 1764 integer transitions and1960 nonpal rows; 18 reference full-port insertion cases certify the arbitrary-length step identities.

## 3. All-width obstruction to stationary BBBD exterior

A full stationary-prefix return with this terminal cycle would solve the problem, since the centered suffix returns and actual width grows by two. We checked this gate without a spatial cap bound.

For each fixed ordinary spatial cut, use the full temporal vector S_t=(l_t,h_t,d_t) at the nine source clocks, with d_t=0 on F. At an ordinary input coefficient q_t, choose actual high inlet b_t in {0,1}; set lo,u=divmod(q_t+l_t,10), hh,v=divmod(q_t+b_t,10) with hh=h_t. The next coefficient is u+(d_t on G or v on F). The next spatial port is (lo,b_t,v on G or0 on F). These are the original ordinary-column equations. A stationary common prefix imposes q_9=q_0 separately at every ordinary column. The exterior root has (0,g_t,g_t). Enumerating q_0 in0..18 and both b_t recursively covers every physical column history; no limit is placed on the number of spatial columns. A true common prefix is a path from the root.

The complete reachable graph has 1577 vertices,1576 edges, is acyclic, and its longest root path is16. It reaches NO complete Opp9 port vector (even allowing any low-bit history, not only E). Hence:

* No actual pairword under BBBD can have more than16 unchanged leading ordinary coefficients over this macro.
* No arbitrary-width stationary returning exterior, homogeneous or periodic bulk after such an exterior, can sustain an Opp9 fixed cut through this exact macro and return all its preceding coefficients.
* These conclusions do not exclude a translating/nonperiodic exterior or longer temporal return.

For a separate phase-changing head constraint, replace the stationary equality at the first two columns by specified endpoints, then remove all endpoint constraints from every later column. Complete forward closures for (17,9)->(17,9) and (17,0)->(17,9) give respectively20 initial port states/164 total reachable states and8/136. Neither reaches the specific E target. This excludes these two head2 edges with a persistent common Opp9 cut of the required waveform at arbitrary width. It does NOT exclude other head changes, shifted cuts lacking a common stock, or other calendars.

The actual second family establishes (17,1)->(17,0) with net gap gain1. A naive BBBD self-loop on the head (17,9) or reset (17,0)->(17,9) cannot complete it with this exact terminal waveform. The next constructive objective is a second different calendar, or a nonstationary returning head relation that avoids these forbidden edges, restoring the left stack as well as the terminal. The whole unbounded stock cannot be claimed to return from head2 equality alone.

Reproduce: python3 renewal9.py; actual output ended RENEWAL9_PASS. No Lean4.19 executable/checker available here. No changed definitions, uncompiled Lean source, sorry/admit/native_decide, Work or Codex. Current decimal existence remains unresolved.
