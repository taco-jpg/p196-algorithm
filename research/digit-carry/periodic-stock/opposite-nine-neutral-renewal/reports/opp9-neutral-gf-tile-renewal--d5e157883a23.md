# Neutral mixed-tile GF birth, exact inverse rigidity and autonomous-calendar classification

2027-01-01 Pacific. Original decimal reverse-and-add only. **Paper proof and executed exact arithmetic, not a Lean kernel certificate and not an existence proof.** Recovered the initial Opp9 head-budget README and recovery.py, the recent four-flat tile-root and BBBD high-contact checkpoints, and current main README (existence still unresolved). Related prior work: ../ordered-switching-stock-birth-20270101/README.md derives binary-texture flat-burst formulas; here the source may be arbitrary neutral texture, and the inverse GF graph permits even completely nonneutral predecessors before imposing the target. The neutral-only nonlinear replenishment route is narrowed by a structural all-time theorem, not a cap scan.

## 1. Exact classification of all-time neutral, nonconstant cyclic bodies

Use ordinary folded coordinates, q in 0..18, low bit l entering from the left, high bit h leaving to the left, right port (L,H), and digits a,b:

    q+l=10L+a, q+H=10h+b.
    F output a+b; G output a+d, where d is previous b.

On a cyclic spatial body these are the actual interior formulas with cyclic carries. On every non-all-nine neutral word over {0,9,18}, each carry is determined by the nearest nonnine in its respective direction. Write s=0 for coefficient0 and s=1 for coefficient18. A constant body stays constant (including any consistent directional carry choice on the all-nine body).

**F neutrality.** At a nonnine of bit s the output is 16s + bit(previous nonnine) + bit(next nonnine). This is divisible by9 only if both neighboring bits equal s. Therefore F preserves an entire neutral cyclic word iff all its nonnines have one common bit (apart from homogeneous cases). In a nonconstant such row, F replaces each nine by 18(1-s) and leaves every nonnine 18s, giving a binary word with both signs and no nine.

**G neutrality.** For adjacent nonnines of bits s,r the output at the second is 9(s+r). At the first nine of a maximal nine run whose bounding bits are s,r, the output is 9-s+r; at the first nonnine after that run the output is 9+s-r. In the interior of that nine run it is 18-9(s+r). Thus G preserves an entire neutral ring iff every maximal nine run has the same bit on both ends (vacuous for a binary word). Equivalently, a neutral-preserving G places a nine at each seam of distinct source symbols, and shortens each constant-symbol run by one, outputting its corresponding sign (the original sign for a nonnine run, the opposite of the common bounding sign for a nine run).

Every two consecutive source runs have opposite output signs whenever both shortened runs survive. In particular the G output cannot have adjacent distinct nonnines: every retained run is separated by a seam nine. If both signs occur in the G output, some consecutive nonnines of different sign are separated by nines, so the next G fails neutrality; the next F fails as well. Consequently, in any indefinitely neutral and nonconstant history, every G output has only one nonnine sign, and its surviving nonnine runs are separated by AT LEAST TWO nines (adjacent source runs would have opposite signs, hence some run disappeared between surviving runs).

Now let the G output have nonnine runs of lengths a_j>=1 and nine gaps b_j>=2. The next growth is either G or FG; these have identical output on this one-sign-plus-nine word, by the displayed run formula and the F conversion to a binary word. If any a_j>=2, its sign survives alongside the opposite sign from a nine run of length at least2, and no further neutral step is possible. Hence all a_j=1. The next growth produces opposite-sign runs of lengths b_j-1 separated by exactly two nines. The same argument now requires b_j-1=1 for every j. Thus immediately after the FIRST G of an infinite nonconstant entirely neutral cyclic history, the body is, up to cyclic shift, repetitions of (18s,9,9). Its period must be a multiple of three. Each later growth (optionally preceded by F) swaps the lone sign and shifts it left by one. The intervening F gives the binary period-three word.

This is a classification for ALL spatial periods, with no upper bound and no assumption of temporal periodicity. It also gives a constructive local return of the period-three body. The cyclic proof does not itself glue a physical exterior or true terminal.

**Autonomous-clock consequence.** No two successive F can occur after the first G in this nonconstant neutral history: a single F gives both binary signs, on which F would fail. In a genuine positive integer orbit the outer coefficient q0>=1 transforms by F: 2q0+b, or G: q0 mod10+1, with b the true incoming high bit. Any run of at least two successive G must end at q0=1 (the only consecutive growth possibility starts at9 or18, via10 to1). This forces at least two successive F. Therefore a genuine head sharing this entirely neutral cyclic body must eventually use strict GF. It cannot support a genuinely variable all-time calendar with infinitely many FF. This restriction does not cover nonneutral intermediate rows, changing cuts, or a homogeneous body with nonneutral walls.

The actual period-three body remains useful because its G-source binary phase can be nonpalindromic through an odd exterior head17, and its F-source one-sign-plus-nine phase itself has an odd coefficient9. The latter does not require a high coefficient in every body phase.

## 2. Exact arbitrary-width GF inverse grammar (nonneutral sources allowed)

Consider a target ordinary interval in the binary period-three pattern (0,18,18) or (18,0,0), after two genuine clocks GF. Require all columns of the interval to be ordinary already at the G source (exclude any G-newborn central pair). No periodicity, neutrality, or finite cap assumption is imposed on the source or middle row.

A spatial cut has five-component port S=(l,h,d,L,H): the first three at G (pending digit d), and the last two at the following F. For each q in0..18 and high inlet hh at G, require (q+hh)//10=h, compute q1=(q+l)%10+d, and for each high inlet HH at F require (q1+HH)//10=H. Then

    q2=(q1+L)%10+(q1+HH)%10
    S'=((q+l)//10,hh,(q+hh)%10,(q1+L)//10,HH).

The complete graph has the 160 possible S at each of the three target spatial phases. Keep precisely the edges producing the specified target coefficient and advance the spatial phase. The attached exact certificate enumerates all edges, with no width bound or omitted source values. For each complementary target the results are:

    480 vertices, 456 edges
    exactly one cyclic SCC, 8 vertices, 11 internal edges
    graph outside that SCC is a DAG of longest path 8
    no ingress into that SCC from outside
    exactly two exits, each to a sink
    all internal and exit edges have BOTH q and q1 divisible by9.

**All-width conclusion:** if the specified target interval contains at least NINE consecutive retained ordinary columns, every source and intermediate coefficient on that entire interval is neutral. Indeed the path must meet the SCC, cannot enter it from outside, and can leave only at its last edge; even that edge is neutral. This is an exact finite-state reachability proof of an unbounded-width statement, not an inference from a finite collection of input words. In particular GF cannot regenerate a long centered binary period-three stock directly across a nonneutral marker occupying any retained column of that interval.

For target (0,18,18), at spatial phase0 the recurrent SCC has just two cuts

    A=(0,0,0,0,0), B=(1,1,0,0,0).

Its complete three-column paths between these cuts give the following branching grammar. Every tile has the SAME middle word (0,9,9), target (0,18,18).

    A -> A : (0,9,0) or (0,18,0)
    A -> B : (0,18,9)
    B -> A : (9,18,0)
    B -> B : (9,18,9).

The five labels and exact full-port connections are checked independently by composing three of the elementary arithmetic edges. Thus arbitrary ordered paths concatenate, including transitions between the two source carry states. This is not an assumption of independent choices where the ports disagree. There are F_(2k+1) distinct length-k tile sequences starting at B (F_1=F_2=1): the path-count matrix has rows (2,1),(1,1), giving the two-step Fibonacci recurrence. All such sequences coalesce to the same middle and target body, even if initially irregular and lacking any spatial period three. The inverse rigidity explains why none can contain an ordinary nonneutral marker in this stock.

## 3. Actual eight-clock mixed-tile construction with growing true center

Choose ANY k>=1 and any of the length-k paths from B in the above grammar. Let W be its concatenated ordinary source tiles. The actual even folded seed is

    C0 ++ W
    C0=(17,8,2,0,18,9).

Realize as canonical positive decimal digits by taking high digit max(0,q-9) and low digit q-high at each pair, concatenating high digits then reversed low digits. The leading/trailing digits are8,9, so this is a real finite nonpalindromic positive integer. The exact autonomous calendar is (GF)^4, with the following cap, body period, and true center table (c=twice the actual middle digit; dash means even width).

 t   cap                    body period     length     c
 0   17,8,2,0,18,9          W               3k         -
 1   8,16,10,2,9,9          0,9,9           3k         0
 2   17,13,1,5,18,18        0,18,18         3k         0
 3   8,12,5,6,14,18         9,9,18          3k+1       -
 4   17,4,11,13,9,18        0,0,18          3k+1       -
 5   8,12,6,6,4,9           9,0,9           3k+1       0
 6   17,4,13,12,8,18        18,0,18         3k+1       0
 7   8,12,8,7,11,17         18,9,9          3k+2       -
 8   17,4,17,15,3,16        18,0,0          3k+2       -

The body at each t>=1 is the indicated periodic word truncated to the exact number of ordinary pairs. For clocks0..7 the full cap-to-body ports (l,h,d), with d=0 on F, are

    (1,1,0),(0,0,0),(1,0,8),(1,1,0),
    (1,0,8),(0,0,0),(1,1,9),(1,1,0).

Direct cap normalization from true l0=0, and back from the specified h, verifies the actual overflow and all emitted cap coefficients; at G the outgoing pending high digit is also checked. At t0 and t1 this is precisely start cut B of the grammar. Each entire tile path ends at A or B, so at t0 the even terminal has l=h and d=0. The genuine G creates raw center2d=0; at t1 the odd terminal has l=h=0 and c=0, preserving that center through F. These statements apply to any number or order of tiles, by exact port composition.

For t>=2, full-period insertion preserves both directional carries and the G pending digit. The true terminal updates can be verified at the residual phase: t2 and t6 have odd center0, l=1,h=0,d=8, so the G-newborn ordinary pair is (0+1)%10+8=9 as required at the next phase. At t3 and t7 the even terminal has both bits1. At t4 the even terminal has both bits0 and d=0, creating center0, and at t5 both bits0 leave that center unchanged. This proves the table uniformly for every k and every permitted tile path, with actual width growth4 decimal digits (two folded pairs). No independently imposed clock or virtual terminal occurs.

At all G-source rows and the final endpoint, q0=17 is odd. At all intervening F-source rows at least one ordinary body coefficient is9. Hence every displayed physical row is nonpalindromic. The entire terminal stock is nondepleting during this macro and the genuine head17 returns four times, but the six-cell cap itself has not returned. No inference of all-time safety is made from this eight-clock identity or the unbounded number of seeds.

The cap was found by composing exact temporal port edges with forward/backward search, enforcing q0=17 on each G-source and8 on each F-source, and reaching the mixed-tile cut on the first GF followed by the period-three body ports on later GF. Exploratory 5- and 6-macro searches stopped at a 250000 combined-state budget; no absence inference from those limits. The published certificate verifies the concrete cap trace independently of that discovery.

## 4. Complete stationary-cap obstruction for the fundamental 12-clock return

Six GFs would restore the body phase and parity and increase ordinary pair count by three. A fixed-width returning cap at this fundamental period would close the construction. Use the full 12-clock temporal port vector of the elementary folded equations, exterior root (0,g,g) at each clock (pending digit zero for F). For every spatial column choose q0 in0..18 (positive at the first column), enumerate both actual high inlets each clock, and require q12=q0. This includes all possible stationary returning cap widths. At the body cut there are six possible phase/sign target vectors from the binary period-three source and its 12-clock history.

The complete forward closure from the exterior root contains 640 nonempty-prefix states and 640 labelled edges including the root edges. None of the six targets is present. Every possible finite stationary returning exterior for this precise 12-clock neutral period-three architecture is therefore excluded, without a spatial cap bound. This does not exclude longer temporal multiples, moving cap boundaries, or nonneutral recharge with different clocks.

## 5. Execution and status

Executed python3 certificate.py (Python networkx dependency):

    RING CONTROL 29496 168 [(2, 0, 0), (3, 18, 12), (4, 0, 0), (5, 0, 0), (6, 42, 12), (7, 0, 0), (8, 0, 0), (9, 108, 12)]
    GF INVERSE (0, 18, 18) 480 456 8 11 outside depth 8; no ingress; two neutral exits to sinks
    GF INVERSE (18, 0, 0) 480 456 8 11 outside depth 8; no ingress; two neutral exits to sinks
    PHYSICAL MIXED TILE 986 7888 8874
    STATIONARY GF12 640 640 6 0
    NEUTRAL_RENEWAL_AUDIT_PASS

The small-ring controls are independent tests of the all-period paper theorem, not its proof. The inverse and stationary-cap graphs are complete finite arithmetic certificates with explicitly justified arbitrary-width interpretation. The 986 finite seeds (all admissible paths k=1..7) give 7888 exact original integer transitions and 8874 nonpalindromic rows; the port composition proves the arbitrary-k identity. Lean 4.19 executable and official kernel checker unavailable in this execution environment; no changed definitions, uncompiled Lean source, sorry/admit/native_decide, Work or Codex. Current repository and public references remain unresolved.

Next constructive gate: a moving nonneutral exterior under strict GF that expands the period-three stock without exceeding physical width growth, or actual contact-induced transfer into a different nonneutral body supporting variable clocks. The pure-neutral cyclic sector cannot realize a genuinely variable calendar; any future neutral-stock replenishment must either change cuts or pass through nonneutral phases and cannot use GF to absorb a nonneutral marker into a long surviving binary period-three interval. The mixed tile family is a finite birth, not an infinite renewal.
