# Physical gap erosion, forced head-calendar slip, and exact one-column gap replenishment

2027-01-01. Continuation of cyclic_carry_repair.md, researcher #1122.
Status: universal local paper proof with exact finite recurrence certificates and independent literal integer replays; not Lean-checked, not an all-time renewal. Current repository root README (blob 883cd9f73b9cb847899faca442af6a76dc0c1275) reports existence unresolved.

## 1. Original physical two-sided recurrence, including q=9

For a positive actual decimal numeral of true width W, take its digit-pair sums q_i=d_i+d_(W-1-i), 0<=i<W. Let u_i be outgoing ordinary carry into the next higher column, computed from the LSD with u_(-1)=0; let v_i=u_(W-1-i), equivalently the reverse-direction scan v_i=[q_i+v_(i+1)>=10], v_W=0. Thus u_i=[q_i+u_(i-1)>=10]. Let g=u_(W-1)=v_0 be the actual physical growth bit. The actual output digit y_i=q_i+u_(i-1)-10u_i, and y_W=1 iff g=1. Its width is W+g (for positive input this is exact). Reflect the actual digits; no symmetry of u or v is assumed:
    F: q'_i=2q_i+u_(i-1)+v_(i+1)-10(u_i+v_i).
    G: q'_i=q_i+q_(i-1)+u_(i-1)+v_i-10(u_i+v_(i-1)), i>=1 in the old range.
    G: q'_0=1+q_0-10u_0.
The F expression applies also at i=0 with u_(-1)=0. These follow directly from the original digit normalization and actual reflected indices; in particular a 9 may have different carries on its two orientations. In an untouched interior constant k!=9, both outgoing bits reset to b=[k>9], d=k-9b, and the next interior bulk is 2d under either clock. Starting with k=8, the bulk phase cycles 8,16,14,10,2,4,8. This is independent of the growth/flat calendar.

## 2. All-time obstruction to a separated island renewal under strict GF

This is a boundary induction, not a search over horizons. Track a physical gap of g>=1 consecutive uniform bulk sites k between arbitrary interiors; the facing adjacent nonbulk values are called fronts. Require both fronts belong to the following phase sets:
    phase 0 (k=8):  {6,7}
    phase 1 (k=16): {14,15}
    phase 2 (k=14): {9,10,11,12}
    phase 3 (k=10): {4,5,6,7,8}
    phase 4 (k=2):  {1}
    phase 5 (k=4):  {3}.
The initial 7-run gap of cyclic_carry_repair.md meets phase 0. The rest of the interior need not be uniform, disjoint or unchanged. Assume actual G at even phases and actual flat at odd phases, as long as the tracked gap survives. The complete edge-state proof is as follows.

Consider the right-facing front x at actual index a, with bulk immediately to its right and unknown incoming carry p from its interior (p is any bit). At x the outgoing carries are u=[x+p>=10], v=[x+b>=10]. On G the new right-facing edge value at a+1 is k+x+u+b-10(b+v). On F, if u!=b, the gap-side value at a+1 is 2d+u-b; otherwise the edge stays at a with value 2x+p+b-10(u+v). The former F expression assumes at least two gap sites; the one-site collision is treated below. Substituting the above phase sets gives exactly:
    phase  clock  old x   next right edge value  advance
    0      G      6,7     14,15                  1
    1      F      14,15   9+p,11+p               0
    2      G      9       4+p                    1
    2      G      10..12  x-4                    1
    3      F      4..8    1                      1
    4      G      1       3                      1
    5      F      3       6+p                    0
All entries lie in the next phase set, so the boundary induction is unconditional in the unknown interior carry. No assumption that the interior tape is symmetric was made. For the other front use physical reflection at true width W+g_clock: on G its low coordinate remains unchanged (the mirror of a right-front advance by 1); on flat phase 3 it retreats one into the gap, otherwise remains. Consequently the consecutive gap shrinks by the exact respective amounts 1,0,1,2,1,0, while positive. For F phase3 and a one-site gap both adjacent carries into the gap are 0, and its output is 0, not bulk 2. For a two-site gap the two outputs are both 1, not 2. On G a one-site gap has two adjacent distinct new front positions and no gap. Thus at the contact clock there is no surviving contiguous bulk gap between the tracked fronts. F phases1/5 have both facing carry bits equal to b, including the one-site case. This proves the gap evolution up to collision without an artificial requirement of >=6 separation at each subsequent clock.

Each six-clock cycle erodes EXACTLY five gap sites and grows the true width by three. A finite initial gap cannot persist under arbitrarily many such strict-GF cycles: at most ceil(g_initial/5) cycles until contact (or an earlier actual calendar exit). This remains true even if material on the other sides of the fronts has already collided or undergone arbitrary changes. It rules out all-time use of the same finite separated 7-run gaps and independent carry-histogram controls under strict GF. It does NOT rule out a collision generating a new gap, a different bulk, a different actual calendar or a different Lychrel family. No log-density estimate, cap-grid census, or finite-horizon inference is used.

## 3. A forced actual calendar slip for the entire existing cyclic repair source family

The q0=17 followed by 26 copies of 8 head prefix is present in every cyclic_carry_repair.py source (first old medium island begins at 3R, R>=9), independently of all island placements, widths or stock. It is an exact sufficient prefix to determine the following actual calendar. The source width is >=54 so the retained prefix lies in one half; widths never decrease.

To prove exact determination from a finite prefix, trim any trailing 9s until its final q differs from 9. The reverse-direction scan is reset at that last position, irrespective of the unknown middle. Compute v backward and u forward from the physical zero inlet. The true growth bit is v0. For G retain the prefix through the last known index using the G recurrence, including its actual new leading 1. For F discard the final position (whose next value needs unknown v_(i+1)); the remaining values are determined by the F recurrence. Induction gives a certified prefix of every actual orbit for all starts with the stated head. The explicit initial length 27 yields:
    t=0..37: heads 17,8 repeated 19 times
    t=38..46: heads 16,7,15,6,12,3,6,13,4.
    t=44 prefix [6,10,18,13]
    t=45 prefix [13,1,18]
    t=46 prefix [4,5,10].
All these are obtained by the two exact arithmetic recurrences above, implemented in head_certificate() (no free choices of carry or clock). For t=0..43 the actual calendar is (GF)^22, then t=44 is flat rather than growth, and t=45 grows. So the actual 46-clock calendar is (GF)^22 FG. In particular no larger stock, additional 7 islands, modular histogram solution or distant placement can enforce indefinitely the originally hoped-for strict alternating calendar in this source family. All 46 physical outputs are nonpalindromic: every growth source head differs from 11, and each flat source has a retained q>=10 (verified in the same exact prefix certificate); use the repository's original overflow/no-overflow palindrome criteria. For the source itself, the cyclic family has distinct leading and units digits. The calendar also satisfies the required 2G-T<=3 (in fact <=1) at every prefix. This is a finite exact obstruction to an all-time calendar premise, not a proposed all-time orbit.

The alternative coalescent source in cyclic_carry_repair.py changes q at index2 but leaves the initial reduced word and actual next q equal, so the later head obstruction also applies after its coalescence.

## 4. Positive pivot: actual slip-induced halo absorption replenishes a gap

Unlike strict GF, the *forced* FG slip admits a true gap increase. Consider two 7-runs of independently arbitrary lengths >=101 separated by >=100 bulk 8 sites, with the same exact physical head prefix as above. They may be embedded anywhere in the low half provided these windows are interior and the reflected copies are consistent. At the right endpoint of either run (or the reflection of its left endpoint), take the known physical window on initial relative indices -100..100: 101 copies of 7 followed by 100 copies of 8. Other actual digits are arbitrary.

For an exact local-window certificate, trim initial/final 9s until both ends reset the corresponding physical directional carry. Compute both scans, then on G retain indices lo+1..hi, on F retain lo+1..hi-1. This is the original recurrence and proves by induction every retained coordinate independent of the rest of the numeral, including arbitrary contact outside the window. Use the actual head-determined calendar from Section 3. The following are the last five retained rows (r is rightmost nonbulk index inside known window, relative to the original endpoint; stencil is q_(r-1),q_r,q_(r+1)):
    t   retained interval   r    stencil
    42  [-58,79]           28    7,6,8
    43  [-57,79]           29   13,14,16
    44  [-56,78]           29    7,10,14
    45  [-55,77]           29   16,1,10
    46  [-54,77]           29   12,8,2.
The entire retained windows follow from window(), not from extrapolating a numerical orbit. In particular at t=44, the front is x=10 with interior incoming p=0 (preceding q=7), and gap bulk is14 with b=1. The actual F changes edge to 2*10+0+1-20=1, with no advance, and bulk becomes10. At t=45 the actual G sees the other symbol 1 in the class {1,10}; therefore the rightmost output at r+1 is 2, exactly the new bulk. The next inner output at r is 8, from the retained stencil; hence the one-column absorption is exact, not merely a lower bound. The true width increases, but this right front does not advance. Reflection implies the opposing left front advances one column away from the gap. Consequently the gap length increases by exactly one on the physical slip's second clock. All gap positions away from these fronts remain the corresponding constant bulk by the local recurrence. In the first 44 clocks the gap eroded exactly 36 sites, so net gap change after all 46 clocks is -35. It is a genuine stock birth, not sufficient net renewal. The construction applies to arbitrarily long independent runs/gaps and can be embedded in the long-run species of the previous cyclic-carry family for sufficiently large R and stock, by freely reserving gaps >=100. No factor retention past the previously proved seven clocks is claimed.

This is a distinct branch from adding another island species to finite residue constraints. It shows exactly why the previous strict-GF all-time renewal fails and identifies a real endogenous phase slip that can replenish stock. Next analytic target: derive a variable-calendar collision/repartition macro with positive net gap change (rather than one isolated stock birth), maintaining physical head/terminal, carry debt compensation and a nonpalindromic invariant. No branch switching after same-next is permitted.

## 5. Independent exact replay and status

front_gap.py was executed with Python in the current container. 30 boundary table rows, 2,856 literal decimal one-clock gap checks with arbitrary surrounding material and both interior carry bits, 324 actual multistep gap contacts over 8,712 verified alternating clocks (36 additional actual runs exited the strict calendar before contact and were not forced to continue), exact head and arbitrary-length window certificates, and 27 actual long-run phase-slip examples over 1,242 physical clocks passed. Literal decimal reversal is used in the replay. Universal boundary and prefix claims follow from the algebra and exact finite recurrence certificates, not from these sample counts. No local Lean executable (which lean returned empty); Lean 4.19 kernel verification remains pending. No custom axiom or accepted existence theorem. Public sources checked on 2027-01-01 also report the decimal question unresolved. P196 remains open.
