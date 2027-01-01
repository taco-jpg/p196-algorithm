# BBBD: 15-coefficient return, double centered renewal and arbitrary-width head rigidity

2027-01-01 Pacific. Original decimal reverse-and-add only. **Paper arguments plus executed exact arithmetic, not a Lean kernel certificate, not an existence proof.** Parent: ../opp9-dbbb-terminal-renewal-20270101/README.md. That checkpoint achieved the first exact centered return but changed head2, and ruled out two candidate head2 edges.

## 1. Genuine positive finite families

Let W=BBBD=GFGFGFGFF, E=(1,0,1,0,1,0,0,1,0) be the opposite-port low carry vector at its source clocks, and R=(4,9,11) the even true terminal. Concatenations below are ordinary folded coefficients, not decimal strings.

A. Fifteen unchanged leading coefficients, with nondepleting stock and complete actual center return:

    P15 = (17,1,3,3,8,4,9,0,8,7,4,0,3,5,10,5,3,14,9,9)
    O15 = (17,1,3,3,8,4,9,0,8,7,4,0,3,5,10,15,13,7,10,9)
    P15 ++ 9^M ++ R  --W-->  O15 ++ 9^(M+2) ++ R

For every M>=12, both endpoints have opposite ports and actual even width. The left last nonnine moves +1, the center-facing first nonnine moves +2, and the maximal nine gap increases from M+2 to M+3. The final tip is 10, not a restored 14. On the next W the port waveform fails after two clocks, so this is not an inductive exterior return.

B. Two genuine consecutive complete terminal returns:

    P2  = (17,1,3,3,8,4,9,0,8,6,2,7,9,14,9)
    O2  = (17,1,3,3,8,4,9,0,8,7,14,18,14,11,14)
    O22 = (17,1,3,3,8,4,9,0,8,11,7,9,14,9,7,18,11,6)

    P2 ++ 9^M ++ R
      --W--> O2 ++ 9^(M+2) ++ R
      --W--> O22 ++ 9^(M+1) ++ R.

The same first nine exterior coefficients remain unchanged at all three macro boundaries. All 18 source clocks have the *same* opposite-port history E on each nine-clock macro, at a single genuine cut. Both macros return the entire terminal R and actual even width. The left front advances +1 then +3; the center-facing front advances +2 on each. Maximal gap length is M+1, M+2, M+1 at boundaries. Four new folded pairs exactly account for the two macros' eight physical digit births. At clock18 the gap is still all nines but its carries have become (0,0), since the last exterior nonnine is 6 while the first terminal nonnine is 4. The genuine next clock is G, and each interior nine whose preceding cell is also in this gap produces 18: both normalized digits are9. This supplies an exact nonlinear high-stock birth rather than another Opp9 return. It does NOT establish safe indefinite reuse of the newborn high stock.

C. A smaller control family:

    (17,1,3,10,4,16,9,9) ++ 9^M ++ R
      --W--> (17,1,3,9,2,12,10,9) ++ 9^(M+2) ++ R.

Valid M>=3. First three coefficients return, gap grows by one; following W loses the required port at source clock2.

## 2. Why these identities hold for every stock length

Represent a positive integer by high digit max(0,x-9) and low digit x-high for each coefficient x, concatenate high digits then reversed low digits. Leading digit8 and trailing digit9 ensure positivity and initial nonpalindromicity. For each minimal M (12 for A/B, 3 for C), the published audit calculates the whole genuine folded trajectory with true center, and independently the original integer n+reverse(n). At each source clock it verifies two adjacent nines around the designated cut and the full port (l,h,d)=(E[t],1-E[t],9*E[t] on G; d irrelevant on F). Inserting a nine there preserves l,h because floor((9+b)/10)=b for a bit b. The output digits are 9(1-l) and 9l. On G the incoming pending digit is precisely 9l, which is also the outgoing pending digit. Thus the insertion is a literal local loop preserving the output nine, clock, every other column history and actual center. Induction on added nines and on the nine or eighteen source clocks proves the family identities and all claimed source/output safety. Each interior pair of emitted digits consists of 0 and9, so each new integer is nonpalindromic. The endpoint port is determined by the explicit endpoint words, including the matched00 birth. No infinite stock or imposed artificial center is used.

The witness discovery used forward stationary-prefix paths (1577 paths for W) and exact reverse temporal port bridges to E. Reverse column generation fixes the right l,h,pending digit vector, chooses q0 in0..18 and the incoming low bit at each clock, and on G chooses the left pending digit0..9; all possibilities are checked against the original carry equations. A reverse ball of four columns had 160,3393,138194,2680471 distinct vertices by successive radii. We explored bridges up to six columns from stationary paths and then replayed complete physical successors. This is a positive witness search; no completeness claim for multi-macro return or bridge length. The arithmetic audit does not rely on the synthesis graph or those ball counts.

## 3. Exact necessary recurrent head language for repeated W with E

For an ordinary spatial cut, let S_t=(l_t,h_t,d_t), 0<=t<9, d=0 on F. For input column q_t and chosen high inlet b_t, set (lo,u)=divmod(q_t+l_t,10), (hh,v)=divmod(q_t+b_t,10). Require hh=h_t. The next q is u+d_t on G and u+v on F. The next spatial port is (lo,b_t,v on G or0 on F). The exterior root is (0,g_t,g_t). The centered target is (E[t],1-E[t],9E[t] on G or0 on F). This finite graph encodes all real ordinary column histories with a common interior cut during one macro; it does not place a bound on spatial width. As in the parent, later unrestricted reachability is a relaxation of physical words, so absence is a valid obstruction, and presence alone is not a full orbit.

At the first column, every possible W source value is 17. On infinitely repeated W, its endpoint must therefore also be17. Group second-column paths by ordered pair (a,b) of initial/final coefficients. There are 29 necessary edges before the target condition, with infinite-path vertices {0,1,9,10}. Within these four vertices there are 11 edges. Exhaust unrestricted spatial closure from each of the following five edge port sets:

    (0,9): 136 vertices
    (9,0):   8 vertices
    (9,1):   8 vertices
    (9,9): 164 vertices
    (9,10): 24 vertices

In every case the centered target is absent, proved by enumerating all reachable states and checking closure, not by a width cap or a time limit. The residual directed graph has infinite-path vertices {1,10} and only recurrent vertex1. Thus **any infinite history of successive W macros with the target waveform eventually has exterior head (17,1)**, independently of the length of the ordinary stock or any nonperiodic deeper stack. A genuine macro may use a different common cut from the preceding macro; only existence of a common cut within each macro is required.

Now enforce this fixed head2 at all sufficiently late macros. Applying the same exact third-column grouping initially yields nine infinite-path vertices {1,3,5,7,8,10,12,14,16,17}. The audit exhausts 24 additional absent-target closures (all at most168 states). The residual recurrent set is {1,3,7,10,12}. On this set the remaining allowed edges are

    1  -> 1,3,7,10,12
    3  -> 1,3
    7  -> 1,3
    10 -> 1,3,7,10,12
    12 -> 1,3.

Any infinite physical history with this W/E architecture must eventually obey these edges. This is a necessary language, not a claim every surviving edge is physically realizable, much less that edges concatenate into a complete finite-seed orbit. It permits genuinely variable third-column phases. The double terminal witness takes the fixed 3 phase, but fails after the second macro. This is new relative to the parent's individual 0->9 and9->9 exclusions.

## 4. Verification and remaining gate

Run python3 audit.py. Executed output: HEAD GRAPH PASS; HEAD3_TERMINAL_PASS; LONG RETURN PASS. There are 98 short-control seeds with 882 certified motif transitions and 980 nonpal rows, plus 178 long-return seeds with 2403 motif transitions and 2581 nonpal rows. All 36 reference insertion loops are checked on true physical carry histories. Extra post-macro failure checks are not included in those transition counts.

The double terminal construction now gives an exact phase-changing handoff from an Opp9 gap to a homogeneous high18 stock at a genuine growth clock. A further nonlinear contact must replenish the protected gap, or another exterior path must keep the E waveform. Fifteen returning coefficients are not a returning whole exterior. No inference of existence from arbitrary M or two complete macros. No Lean4.19 executable available here; no uncompiled Lean source, modified definitions, sorry/admit/native_decide, Work or Codex. Current public sources still describe decimal Lychrel existence as unresolved.
