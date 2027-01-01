# Ordered switching-stock births with independent prefix charges

2027-01-01 UTC. Paper proof and executed exact arithmetic controls, not Lean-certified; no decimal Lychrel witness. Uses original physical folded transducer (lean/P196/FoldedCarryTransducer/Definitions.lean) and original step_palindrome_iff. Distinct from fixed matched18 wall obstruction, strict GF head constructions, and individual contact computations. Current README reports unresolved existence; reviewed standalone centered/dual-high recharge commit d1e55ba7236cab3af0fc0bb37e3d6d5dcf9fd4e1.

## 1. Exact ordered texture arithmetic

Write raw folded q outside-in, l_i incoming low carry and h_i outgoing reflected high carry, a_i=(q_i+l_i)%10, b_i=(q_i+h_(i+1))%10. Real F emits a_i+b_i, real G emits a_i+b_(i-1) (head delayed digit 1). All indices here are actual ordinary pairs with enough margins. The nearest non9 resets each carry. For a binary texture x_i in {0,1}, put q_i=18*x_i, u_i=x_(i-1)+x_(i+1). After j actual F clocks, j=1,2,3, the respective exact interior rows are

    q^1_i=16*x_i+u_i
    q^2_i=12*x_i+3*u_i
    q^3_i=4*x_i+7*u_i.

Proof: q,q^1,q^2 have carry reset bit x_i and never equal9, so F is 2*(q_i mod10)+x_(i-1)+x_(i+1). q^3 also never equals9; its reset bit is y_i=majority(x_(i-1),x_i,x_(i+1)). These statements are local with adequate actual margins, not cyclic or arbitrary-clock assumptions.

On the ensuing genuine G, define z=x_(i-1)+x_i, w=x_(i-2)+x_(i+1), D=w-z. Direct reflected carry cancellation gives the respective outputs

    R_1=8*z+w
    R_2=6*z+3*w
    R_3=11*z+7*w-9*(y_(i-1)+y_i).

For all three, R_j is divisible by9 iff D=0: modulo9 the expressions are D,3D,7D respectively, with -2<=D<=2. In particular D is the exact ordered marker test, not a count of symbols. Equivalently D=z_(i-1)+z_(i+1)-2*z_i, the discrete second difference of adjacent-bit mass.

**All-width return obstruction:** if two adjacent 4-bit windows have D=0, the 5-bit word is constant or alternating. Indeed the only permitted 4-words are 0000,1111,0101,1010,0011,1100; the last two cannot be extended on either side with another permitted window. On a contiguous interval of neutral R_j of length >=2 the entire source 4-window union is therefore constant or alternating; the output is uniform (0,18 or9 respectively). No nonconstant neutral texture can pass such an extra-flat-burst/G on a surviving contiguous interior and return wholly neutral. Intermediate rows need not be neutral; cuts may move, provided the stated overlap exists. Does NOT exclude interfaces or regenerations with nonneutral markers.

For comparison, one immediate G on q=18*x gives 9*z. With no adjacent ones it is matched-low {0,9}; with no adjacent zeros it is matched-high {9,18}. In a matched row q=9*r+9*x (r the matched carry), F gives 18*x and G gives 9*z. Thus OR/AND dilation/erosion gives a two-growth shift of the original binary texture when isolated ones have one or two separating zeros. This is an interior relation only. A genuine head avoiding FF forever eventually has strict GF: consecutive G can only begin at raw outer9 or18, and then force 9->10->1 or 18->9->10->1 with subsequent FF. No autonomous variable-calendar closure is obtained by simply assuming the neutral morphology.

## 2. Exact arbitrary-number-of-cuts birth at an actual head, with true center

Choose k=1,2,3. Let a finite binary texture x alternate except at isolated double bits x_(i_j-1)=x_(i_j), with i_1=12, all separations >=12, and at least 12 alternating bits after the last defect. For every ordered desired packet-sign list s_j in {0,1}, choose the repeated bit b_j=s_j for k<3 and b_j=1-s_j for k=3. The separation Delta_j can independently be 13+2*u_j if b_j=b_(j+1), or 12+2*u_j otherwise, any u_j>=0. This is exactly the parity relation between successive double bits; it constructs every such texture by alternating between defects.

The first F on the matched-low block 9*x gives 18*x. Apply k further F then G. Section 1 gives at each double position i_j the exact 3-cell packet centered at i_j:

| k | double 00 | double 11 |
|---|---|---|
| 1 | [8,2,8] | [10,16,10] |
| 2 | [6,6,6] | [12,12,12] |
| 3 | [11,14,11] | [7,4,7] |

All remaining cells between packets are exactly9. Each packet is strictly low or strictly high throughout; s_j is its reset bit. On the next real F every gap of length Delta_j-3 becomes exactly

    18 if (s_j,s_(j+1))=(0,0)
    0  if (s_j,s_(j+1))=(1,1)
    9  if s_j != s_(j+1).

The last case has actual opposite low/high ports. This is a genuinely ordered two-state resource rule, not independent arbitrary choices of gap species: the edges 00,11 are matched 18,0 births, and 01/10 are Opp9 transfers. Every allowed sign path and every set of independent length increments 2*u_j is realizable. Distinct 0/18 matched births need not remain at any fixed center distance. The rule permits arbitrary finite numbers of cuts and independent stock reserves.

To enforce the real clock and center, B=32 suffices. Use the following literal even folded root (every listed cell is a real pair):

    [p] 0^B 18^B 0^B (9*x) 0^B
    p=3,2,1 respectively for k=1,2,3.

Split each q into leading digit min(q,9), reflected digit q-min(q,9), use the true even center. This is a positive finite canonical decimal seed; a 9 in x gives an unequal mirrored pair. The head selects precisely F^(k+1) G F: during the first flats p doubles with high inlet0 (the initial zero guard stays zero, since the head is below9 at each of these flat sources). The growth-ready first sum is 12 or16; after genuine G it is3 or7, so F follows. The 18 shield survives all these clocks, losing at most one boundary cell on each side per clock: if q and adjacent relevant pairs are18, both actual digits are9. It witnesses exclusion of BOTH original bad-source patterns, including the last row. Growth toggles even to odd with the actual center from full normalization. Nothing is asserted for an independently prescribed calendar or a padded/fake center.

## 3. Independent synchronized charge conversion, arbitrary number of groups

Every displayed packet has raw mass18 or36, so at the G output every cut in every intervening 9 gap of a single group has the same raw prefix charge C modulo9. With P_i=sum_(j<i) q_j, real F satisfies

    P'_i = 2P_i-l_i+h_i (mod9).

Consequently all matched newborn 18/0 stocks in this group have charge 2C, and Opp9 gaps have charge 2C-s_j+s_(j+1). These are the exact ordered charge transfers. In particular the same G/F birth group cannot manufacture two different matched stock charges; opposite orientations shift by +1/-1.

But C itself is freely controllable at finite root. Insert [a] 0^B immediately before the texture, after the original guard, with a in 0..8. More generally place an arbitrary finite list of groups [a_j] 0^B (9*x_j) 0^B after the original head/shield/guard, independent textures. A fixed cut deep in the zero guard just after each payload has l=h=0 and, at G, delayed digit0, for all k+2 clocks through the first G. Reason: a homogeneous zero run retains a zero core after trimming at most one cell per side per real clock, so B=32 is sufficient. From the source equality and exact zero full ports, the whole downstream suffix across this cut evolves identically for different payloads upstream; conversely a later payload cannot affect an earlier group across a deep zero guard. These statements use actual full suffix normalization with the same width/parity and true center, or equivalently low carry forward and high carry backward with their reset bits. The actual growth schedule is unchanged by these remote changes.

At this zero cut the physical prefix-charge transport for either F or G is P'_i=2P_i mod9 (G correction is -l_i+h_i-delay_i). Therefore the G-output charge of group j satisfies

    C_j = C_j(base) + 2^(k+2)*sum_(i<=j) a_i (mod9).

Because 2 is invertible modulo9, this triangular relation permits arbitrary independent target C_j by successive choice of a_j in 0..8. It follows that any desired finite list of matched stock charges (including 0,3,6) is realizable in separate groups, each with independently many switching gaps and independent even reserves. All physical clock, high-shield safety and true-center conclusions still hold. This is a birth with charge control, not a return from the existing 139-clock dual-high packet.

## 4. Exact limit of the current construction and next objective

A homogeneous run of arbitrary q retains a homogeneous descendant core of length >=R-2t after t actual clocks (trim one cell at each side each step; for q!=9 carries reset, for q=9 they are constant through the run, and at G both emit terms use cells in the run). Thus turning a long newborn gap back into a dense binary texture with no triple equal bits in that same surviving region costs time at least (R-2)/2. A bounded-time literal recharge preserving the whole region cannot simply reuse this source texture; genuine stock consumption, changing cuts or nonneutral defect dynamics are needed.

The new module supplies arbitrary-number-of-cuts finite birth, exact nonneutral ordered markers under longer flat bursts, independent matched charge control, and an all-width obstruction to neutral-only short return. It supplies NO induction making the birth's target a valid source again, and no fixed finite all-time witness. Next decisive task: follow the three explicit marker species across autonomous subsequent clocks, including complete consumption/contact, and find a source-return or well-founded backwards selector with bounded finite roots. Do not infer existence from arbitrarily many groups or arbitrarily long stocks. The local all-width proof above is not a finite horizon scan.

Executed locally: independent complete integer reverse/add and full symmetric raw-column normalization, all 4/5-bit local formula controls, 528 finite roots through F^(k+1)GF (largest final width 1027), 141 multigroup charge-control roots. Lean 4.19 executable unavailable here; no compilation, official kernel replay or checked theorem claimed. Original definitions unchanged. No branch/PR created.
