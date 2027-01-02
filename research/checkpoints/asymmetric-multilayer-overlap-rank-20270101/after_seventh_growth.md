# Exact post-seventh growth quotient and two-clock obstruction

2027-01-02. Extends the independently checked seven-clock construction at immutable main 9fd29098… (independent_seventh_charge.md), and uses the earlier exact universal growth reset. Original decimal reverse-and-add only. The two-clock continuation is exact and safe for arbitrary actual five-tile words starting C, and its new rank obstruction is scoped more narrowly to the prescribed independent-control slot family. No indefinite recurrence or Lychrel existence theorem.

## 1. A literal palindromic quotient at M7

Use the exact M0,...,M7 from the previous paper, W=2h the width of M0, and X the width-W palindrome comprising oriented tiles C,A,B,D,H and reflected c. Put q_i for the raw column of M5→M6 and b_i for its outgoing carry, i=0..W. As proved in seventh_clock_charge.md, q is symmetric about W/2, all boundary raw values are even and strict for carry (including the center), both exterior q=17, and the C/c interior q and b strings reverse exactly. All other interior q and b words are symmetric. Consequently b_i=b_(W−i), including true center and exterior; no assumption of uniform stock.

Put v_i=q_i−9b_i. Its digit tape V is a literal palindrome of width W+1, with v0=vW=8. The original product identity and reflection using M6's actual width W+2 give M7=11V (also immediate from the universal growth reset). Explicit interior words of V, units-first, omitting the boundary before each X tile, are

| X tile | V interior |
|---|---|
| C | 5,4,4,1,9,9 |
| c | 9,9,1,4,4,5 |
| A | 1 |
| B | 4,4 |
| D | 5,9,5 |
| H | 6,0,2,0,6 |

At the real exterior the first interior 5 of C and the reflected last 5 of c are instead 4. The boundary before each noninitial tile with adjacent X endpoints x,y∈{5,7,8} is 2(x+y)−18−9[ x+y≥14 ], so its digit is 1,3,5 for endpoint pairs (7,7),(7,8),(8,8), and 6,8,2 for (5,7),(5,8),(5,5). This includes the actual center; no padded artificial seam. The extra final v_W is8.

## 2. Exact D after the next actual growth

Let L=W+2, v_(−1)=v_(W+1)=0. The multiplication 11V has raw symmetric adjacent sums r_i=v_i+v_(i−1), i=0..L−1; let c_i=[r_i+c_(i−1)≥10], c_(−1)=0. These are the actual multiplication carries. Since the exterior v=8 and neighboring r=12, leading digit of 11V is9 and units8. Its true width is L, since the final raw8 plus incoming1 is9. Write c^+_i=c_(L−1−i), the directed right carry, with exterior sentinels zero. The actual M7 reverse-add raw columns are

    s_i = 2r_i+c_(i−1)+c^+_(i+1)−10(c_i+c^+_i).

Let g_i=[s_i+g_(i−1)≥10], g_(−1)=0. The genuine exterior s_0=s_(L−1)=17 forces the true growing edge M7→M8, whose width L+1 has leading1 and units7, so M8 is nonpalindromic.

The exact reduced quotient is

    D_i=s_i−9g_(L−1−i),  i=0..L−1,
    D=Σ D_i 10^i,  M9=11D.

This is the actual growth reset, not a repick. Each D_i is a literal digit and D has true width L. For arbitrary U beginning C, its first four reduced digits are [8,4,8,7] and its reflected four agree: v0...v4=[8,4,4,4,1] gives r0...r4=[8,12,8,8,5], and these are strict in both directions. In the actual independent-slot layout, U begins CB, hence r0...r9=[8,12,8,8,5,10,18,17,12,8], all strict. Thus s0...s8=[17,4,17,16,11,1,18,16,5], and the D exterior on both ends is exactly [8,4,8,7,2,1,9,7,5]. Even for an arbitrary beginning-C word the first two D digits 8,4 imply M9=11D has width L+1, leading9, units8. M8→M9 is therefore a genuine flat, nonpalindromic. Both new clocks are safe without any inherited rank assumption.

### The exact bounded local carry grammar

The preceding formulas can be normalized using bounded local context, not a growing unresolved global carry. Any run of r_i=9 has length at most2; the only occurrences are:

* The first interior sum5+4 in a low C, and its reflected sum in c, except the exterior correction4+4. Its neighboring sums are entry8/10/13 and inner8.
* The B-side of a boundary between endpoints8 and8, where v_boundary=5 and B's adjacent interior is4. For B/B both resulting r9 are consecutive between strict8s. For B adjacent C (at its endpoint8), D or H the other neighboring r is10 or11, the B-interior adjacent r is8.
* The H-side of an A/H boundary v=3, giving 3+6=9 flanked by r4 and r6.

All other r are strict. This is exhaustive by the listed V interior words and six possible boundary pairs: A's adjacent interior1, B's4, D's5, H's6, C/c's8-side interior5 and 5-side interior9. The only true-center joins are A/A, B/B, D/D, H/H, C/c; all fall in these cases, including the C/c v=2 seam. The exterior r8,12,8,8 is strict. Therefore each directed c is fixed by the nearest strict r in its direction, passing through at most two ties.

For strict r≤8 we have both outgoing multiplication bits0 and s=2r+the two incoming bits. For strict r≥10 both outgoing bits1 and s=2r−20+the two incoming bits. At r9 both matched low gives s18, both matched high s0, and opposite carries give s9. In the above r9 cases the mixed possibility occurs exactly at an interior C r9 with high entry10/13, or the B-side r9 next to C/D/H at a shared8 endpoint. Each such mixed r9 is isolated and flanked by r8 on one side and r10..13 on the other; their neighboring s are strictly high and strictly low, respectively.

The only other s9 candidates are strict r4 or r14. At r4 the A-side with boundary3 has both multiplication incoming bits0 (other side of A has r≤7; neighboring B/C/D/H-side r7/8/9 is low, including the H/A r9 tie), so s8, not9. At r14:
- D interior has two consecutive14s. At a D boundary with A the neighboring r8 gives one low incoming bit; otherwise r≥10 gives both high bits. Thus one or two s9 occur when a D has adjacent A. The neighboring s are high (r8 yields ≥16 and a non-tied D r14 yields10).
- H-side r14 occurs only at boundary8 against C's 5 endpoint, with neighboring r17 and r6, whose s are both high. Its s9 is isolated.
These D/H s9 runs have length≤2 and both directed growth carries1 because the surrounding s are strictly high. The mixed r9-derived s9 runs are single with opposite surrounding growth categories. There are no further s9s, so every directed g is fixed by a nearest strict s across at most two ties, including actual center. These statements give an exact local normalization grammar for every real oriented word U.

In particular unequal reflected D pairs are **exactly** the mixed r9 motifs above. Each gives a single asymmetric reduced 9/0 pair. With the prescribed repeated-block slot geometry, all substitutions avoid the immutable block-first and block-last C, and each of the N−1 successive low C/C block joins has boundary v8, entry r13, following C interior r9, next r8. So D has at least N−1 unequal reflected pairs (one per distinct join); each independently forces an outgoing multiplication carry of 11D by the universal inverse-growth hit audit. This is a genuine nondepleting-resource count across this one finite growth, not an invariant of future growths.

## 3. Exact next two reflected rank charges

Set Cstar = Σ c_i 10^(W−i), i=0..W (the last c_(W+1)=0), the reflected multiplication carry of 11V, and Gstar=Σ g_i 10^(W+1−i), i=0..W+1, the reflected growth carry of M7→M8. Then reversal of the true multiplication polynomial and of the true growing addition respectively gives

    M8=2 M7−99 Cstar,
    M9=11 M8−99 Gstar=22 M7−99(11 Cstar+Gstar).

In the first equation the raw 11V polynomial is symmetric about (W+1)/2 and has no overflow; the ordinary reversed correction is −99 Cstar. In the second the original universal growth reset gives exactly the extra factor10 on the reversed raw polynomial and the reflected carry penalty −99 Gstar. These identities use true widths L and L+1.

For the particular neutral periodic baseline in independent_seventh_charge.md, each low block begins and ends C, each mirrored high block begins and ends c, L_block divisible by m, N divisible by Q and h=N L_block. Consider the cyclic V/r pattern of the repeated low block and separately the cyclic high block. Their directed c and g are unambiguous because the above strict entries occur in both orientations. The periodic carry sums over indices 0..W−1 vanish modulo Q; each block repeats N times at the same exponent residues. The only differences of actual finite tapes are the following exact physical exterior and center corrections:

* At the low cyclic exterior the first r0..r3=[17,13,9,8] become actual [8,12,8,8]. The c bits at i0,i2 decrease by1; the former mixed s9 at i2 becomes strict17 so g_i2 increases1. Neighboring s changes remain in their strict categories. At the reflected high exterior, the r9 carry was already0 and its s9 carry already1 (incoming high from mirrored r8), so no changes in indices through W−1. The actual extra c_W,c_(W+1)=[1,0], g_W,g_(W+1)=[0,1].
* At the true center, cyclic high starts c after c and its first r_h,r_(h+1)=13,17. Actual C/c seam gives v_h=2 and r_h,r_(h+1)=11,11. All these r are strict high, so c unchanged. Their s change from8,16 to4,4: only g_(h+1) decreases1. Both adjacent s stop any propagation (the previous low r18 gives high s, the subsequent high r18 gives high s). There are no additional corrections.

By the nearest-strict grammar these local changes cannot propagate past the listed boundaries. With W,h multiples of m, the baseline residues are therefore

    Cstar ≡ −10^W−10^(W−2)+1 ≡ −10^(−2) mod Q,
    Gstar ≡ 10^(W−1)−10^(W−h)+1 ≡ 10^(−1) mod Q.

Negative powers throughout the remaining modular calculation mean inverses in the ring, never physical negative positions.

### Exact local slot differences for m≥16

In the specified six labeled slots, right guard is B. The actual padding residues before the slots are −12,−8,−9,−9,−6,−11 mod m. For every m≥16 they are all at least4 after the earlier least-representative choice, hence A/B padding ends in A (odd length uses B then As), so left guard A. Reflected counterpart has guards reversed. Distinct slot windows are separated by at least the fixed B after the earlier slot.

The local r window from the A-side boundary column i=p through the first B-interior column i=p+ell+1 includes all possible changes of c/g from a replacement. Just before this window the preceding A-side r≤7 has strict low multiplication carry; at the first entry r≤4 and s≤8 force actual g0 independently of outside. Just after it, B's interior r8 has strict c0 and s≥16 gives g1 for the opposite direction. In the high reflected orientation these facts are reversed. Therefore the two directed multiplication and growth carries in this local window depend only on the displayed r, with c incoming0 on both sides and g incoming low0/right1. Outside outgoing bits are unchanged. Direct substitutions yield (c and g low orientation in order; cr and gr in high orientation, not artificially reversed low):

| word | r | c | cr | s | g | gr |
|---|---|---|---|---|---|---|
| AA | 2,2,2,2,4,7 | 000000 | 000000 | 4,4,4,4,8,14 | 000001 | 100000 |
| D | 4,8,14,14,10,9 | 001111 | 011100 | 8,17,9,10,1,9 | 011100 | 101110 |
| H | 4,9,6,2,2,6,11,9 | 00000011 | 01000000 | 8,18,12,4,4,13,2,9 | 01100100 | 10100110 |
| BB | 4,7,8,9,9,8,9,9 | 00000000 | 00000000 | 8,14,16,18,18,16,18,18 | 01111111 | 11111110 |
| AAA | 2,2,2,2,2,2,4,7 | 00000000 | 00000000 | 4,4,4,4,4,4,8,14 | 00000001 | 10000000 |
| AB | 2,2,4,7,8,9,9 | 0000000 | 0000000 | 4,4,8,14,16,18,18 | 0001111 | 1111000 |
| BA | 4,7,8,7,4,4,7 | 0000000 | 0000000 | 8,14,16,14,8,8,14 | 0111001 | 1001110 |

These are literal arithmetic tables, not a finite cap search. For a low replacement at p, with slot length ell, its low carry window contributes at high slot weight 10^(W−p−ell) in the reflected tape and the high window contributes at low slot weight 10^p. Multiplying Cstar and Gstar by10 permits all coefficients integral: parse the corresponding c/cr difference strings as length-(ell+2) integers, and parse g/gr differences times10. The coefficient pairs (low window, high window) are:

| replacement | 10 ΔCstar coefficients | 10 ΔGstar coefficients |
|---|---|---|
| AA→D | 1111,11100 | 110990,11100 |
| H→BB | −11,−1000000 | 110110,10110000 |
| AAA→BB | 0,0 | 11111100,11111100 |
| AB→BA | 0,0 | 1098900,−1098900 |

Local c/g changes end at p+ell+1, before the next slot even if no padding, and the surrounding guard strictly resets them. Thus changes superpose exactly, regardless of which copies were selected. Neither the immutable exterior nor center is touched.

## 4. Both next clocks necessarily lose inherited rank for m≥16 in that slot family

Retain the earlier notation Q,R,P713,Qprime,Rprime,k,λ,α,β. D slot p≡−2, H/AAA slots p≡−3, AB slot p≡0; the first two types' low/high slot weights are equal modulo Q. With the previous baseline and table,

    10⁴ Cstar ≡ −100 −877901 k −1000011(91λ+β) mod Q.

Indeed the paired contribution after scaling is (10×12211−1000011)k=−877901k. For the ninth charge, modulo Rprime, the AB and extra H counts α,β vanish (multiples of Qprime), so

    10⁴ (11Cstar+Gstar)
      ≡ −100 +1784099 k −780011·91λ +222222000 λ mod Rprime.

Here paired D total coefficient is 10(11·12211+122090)=2564110; paired H coefficient is 11(−1000011)+10220110=−780011; the primary AAA bundle contributes 22222200·10λ. Baseline 11Cstar+Gstar≡−10^(−2). These equations are valid for the whole specified placement family, not just one materialized stock.

The earlier compensation gives 2k≡−1 modulo Rprime and independent seventh-charge choice gives 20202λ≡111 modulo Rprime: in the latter, T0+1≡111/10, and its primary change is −1010100·(2·10^(−3)) λ. Thus

    2·10⁴ Cstar ≡ 877701−182002002 λ,
    2·10⁴(11Cstar+Gstar) ≡ −1784299+302481998 λ     (mod Rprime).

Eliminate λ by multiplying either line by20202 and using the previous congruence. Both give the exact same constant:

    20202·877701 −182002002·111 = −2470906620,
    20202·(−1784299) +302481998·111 = −2470906620.

No cancellation of a potentially nonunit coefficient is made. If Q divided M8, then R|Cstar by the exact original identity and Q|M7. If Q divided M9 (even allowing M8 to lose it), then R|(11Cstar+Gstar). Either implies Rprime divides 2470906620.

But Rprime=Q/(gcd(Q,99)·P713)>2470906620 for every m≥16. For completeness 10 has order6 modulo both7 and13, since 10³≡−1, 10²≠1, 10≠1. Also 10⁶−1 has valuation exactly1 at both primes. If 6∤m then P713=1; otherwise m=6u and by the elementary binomial valuation identity v_p((10⁶)^u−1)=1+v_p(u) for p=7,13, so P713=91·7^v7(u)·13^v13(u)≤91u≤91m. The valuation identity follows by expanding (1+a)^n for p∤n, preserving v_p(a), and expanding for n=p, increasing it by exactly1 because the first term has valuation v_p(a)+1 and the subsequent terms have strictly higher valuation; iterate. Hence Rprime≥(10^m−1)/(99·91m), which at m=16 already exceeds 2470906620 and increases thereafter. This contradicts either later rank condition.

**Conclusion:** every prescribed independent seven-clock slot construction with m≥16 has actual safe M8 and M9, but neither retains the inherited Q. The entire unbounded-rank monotone packet cannot renew at these next two clocks. This is not a prohibition for different guards, altered C/H/AB distribution, rank regain later, or different-width role switches. The exact D exterior and growing quotient are reusable for a genuine future role; M8 units7 and M9 units8 prevent either from being the immediate mixed-width common target (which requires units1). No further chronology is asserted.

## Verification

AfterSeventhGrowth.lean checks the exact local slot arithmetic/bit tables, coefficient encodings, exterior local raw calculation, and both fixed-constant divisibility eliminations. Physical original-word/tie/center construction, baseline residue correction and all-rank size bound are paper adapters, not claimed imported Lean theorems. Strict Lean4.19 and official kernel receipt must be recorded only after actual replay.

The companion after_seventh_growth_check.js independently executes the constructed actual M7→M8→M9 on selected literal m3 and m4 families. m3 W155844: widths155846→155847→155847, ends98→17→98, D has 5049 unequal reflected pairs; Cstar/Gstar residues357/82 and actual M8/M9 residues621/711 modulo999. m4 W1679832: widths1679834→1679835→1679835, ends98→17→98, D has79081 unequal pairs; Cstar/Gstar residues9889/5544 and both actual M8/M9 residues891 modulo9999. All literal M9 equal11D, tie length and slip grammar match exactly. The local A/B-guard slot coefficient checks and finite baseline exterior/center corrections pass. Symbolic integer charge checks for selected m16,18,42 verify the two eliminated constants, not huge materialized orbits. The proof above, not these examples, establishes the unrestricted safe continuation and the scoped rank obstruction.
