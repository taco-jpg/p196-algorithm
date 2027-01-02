# Exact FGFF stationary exterior: period 12 exists, period 16 impossible

2027-01-01 Pacific. Exact paper reduction, executed finite-state closure and literal decimal regression. No Lean kernel verification or decimal Lychrel existence proof.

Continuation of opp9-stack-head-budget-20261231 and opp9-migrating-packet-train-20270101. The latter has an exact 16-clock migrating packet but no recurrent exterior. Instead of bounded cap enumeration, solve the exact temporal-cut graph at arbitrary spatial width.

## Forced autonomous leading coefficient

Let a physical calendar be indefinitely FGFF, repeated, with F flat and G growth. For the leading folded coefficient x and incoming high carry bit b, F gives 2x+b with x+b<=9; G gives x mod 10+1 with x+b>=10. The only possible starting heads for one complete FGFF block are 5 and 6. To see this, the first F must produce at least 9; if it produces 9 then the growth output is 10, impossible at the following F. If it produces 14 or more, the growth output is at least 5 and the two ensuing flats are impossible. Thus the first F output is 10..13. Starting 6 produces a block endpoint >=12, incompatible with the next block. Starting 5 must eventually return 5 at every block boundary in any infinite such calendar (6 cannot persist). To return 5 its intermediate leading values must be exactly 10,1,2; the four-clock head is (5,10,1,2). This is a necessary genuine-head condition, not a chosen carry calendar.

## Exact temporal-cut automaton

Fix T divisible by 4 and require a stationary exterior prefix whose raw folded columns repeat every T clocks, with an adjacent sufficiently separated opposite-port 9 gap. Each cut state records T bits L_t of incoming ascending carry, T bits O_t of outgoing descending carry, and the preceding descending digit B_t at each G phase (only). At the exterior cut L=0, O=G, B=1 at G. The first column is distinguished and forced by the genuine head just proved.

To traverse one column, choose q(0) in 0..18 (5 for the first column). For each clock t in order choose incoming descending bit h in {0,1}, compute (l',a)=divmod(q(t)+L_t,10), (o,d)=divmod(q(t)+h,10), require o=O_t, and set q(t+1)=a+d at F or a+B_t at G. Retain only q(T)=q(0). The outgoing cut is (l',h,d on G phases). This is precisely the original folded arithmetic: the G shifts the descending digit by one ordinary column; all chosen bits are constrained by both adjacent columns, not freely assigned to a physical integer. At the first column the recurrence also requires the head value at every time. A target cut inside a separated 9 gap has H=1-L and preceding descending digit 9 L at each G. Such a cut propagates a 9 cell unchanged, with both ports constant along the gap at each phase. Any finite stationary T-periodic exterior satisfying these requirements yields a path to a target; conversely each path constructs a conditional periodic prefix with the exact outer boundary and gap ports. Distinguishing the first edge allows the exterior cut state to recur later without imposing the first-column restriction again.

Exhaust the reachable finite cut graph, not a finite spatial width bound. Every omitted state at closure is unreachable by induction on path length. The following are actual C++17 executions (period.cpp, default 3m-state cap):

| T | Reachable ordinary cuts | Opposite-port targets | Status |
|---:|---:|---:|---|
|4|29|0|EXHAUSTED|
|8|365|0|EXHAUSTED|
|12|136652|3|EXHAUSTED|
|16|13169|0|EXHAUSTED|
|20|44159|0|EXHAUSTED|
|24|3000000|0 found|LIMIT, inconclusive|

In particular NO stationary 16-clock-periodic exterior can support the prior migrating packet train, at any finite prefix width, even if the gap port schedule is changed arbitrarily. This also excludes every stationary 16-clock solution for other Opp9 packets under FGFF. This does not exclude higher temporal multiples or nonstationary exteriors.

## Positive period-12 exterior

All three target port schedules are cyclic four-clock rotations of the same 12-bit word 010010101101. One explicit prefix is

    P=(5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4,9).

Its length is 53, including the final nine. Conditional on the exact descending gap bits 1-a_t, a=010010101101, the original carries yield the leading folded values (5,10,1,2)^3, exact P after 12 clocks, exact outgoing ascending a_t and the required preceding high digit at G. Thus this is a finite, nondepleting stationary exterior with a genuine leading carry at every clock provided the matching gap ports are supplied. No infinite actual orbit yet follows: the opposite gap must be closed at the true center.

For a finite physical demonstration take q=P 9^m (13,3), initial odd center raw c=4 (middle decimal digit 2), m>=8. Split each raw pair as high max(0,q-9), low q-high, except leading 5 is split 1 and4. The original integer reverse-and-add realizes 17 successive prescribed physical clocks, including one complete 12-clock head return and a genuine center parity flip. audit.py verifies 25 seeds m=8..32, 425 literal integer transitions, 450 nonpalindromic rows, exact entire folded words through t=16 and nonpalindromicity at t=17. At t=17 the center suffix (6,15,4), c=14 cannot supply the required opposite port, so no claim of indefinite recurrence. For m=8 the explicit positive seed is

    1000070090000040933030800900000410600000000034001000000000000402399999999994669699973384104895992352996998989999985106979933324

The finite result generalizes in space by insertion of nine cells within the gap: opposite ports transmit unchanged, the emitted digits on a pair of gap cells are 0 and9, and an inserted nine stays nine (for G choose an interior cell with its predecessor also nine). This keeps the genuine center unchanged and adds two decimal digits. This is not temporal extrapolation.

## Constructive remaining gate

A matching true-center suffix with relative return after 24 clocks (six G, three new folded columns), or any multiple of 24, would give an actual finite Lychrel seed: glue the prefix, sufficiently long separated Opp9 gap and the matching terminal suffix; the gap grows by three per 24 clocks if the center-relative suffix repeats, so the minimal within-period gap length can be chosen >=2, and induction provides both correct carries and nonpalindromicity at every clock. The initial raw folded odd outer sum itself precludes palindrome. The old 16-clock packet does not match this new 12-clock port schedule. Exploratory forward tests of primitive two- and three-pair anti-complement packets and short center seeds did not produce a periodic terminal return; these are NOT exclusions of longer or nonlinear terminals. The promising task is an exact center-relative temporal-cut closure at 24 or higher multiples, or a variable contact-renewal mechanism, rather than repeating local stack learning or generic cap enumeration.

Lean 4.19/lake absent from this environment, so all results are paper reduction plus executed arithmetic, not a Lean-kernel certificate. No original definitions changed, no Work or Codex. Serotine join returned AGENT_LIMIT. No existence proof.
