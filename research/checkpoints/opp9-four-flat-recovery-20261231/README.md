# Opp9 four-flat recovery: exact moving return and two-front head obstruction

2026-12-31 Pacific. **Paper proof and executed exact arithmetic audit, not a Lean kernel theorem; decimal Lychrel existence remains open.** Parent: ../opp9-stack-head-budget-20261231/README.md. Original definitions: ../../../lean/P196/FoldedCarryTransducer/Definitions.lean. Main README still explicitly reports unresolved existence. This argument is not a finite cap enumeration.

## 1. A missed pop immediately after G cannot recover tip4 in three consecutive flats

Track an ordinary Opp9 gap. Normalize the left tip to a low coefficient x in 0..8 by complementing all local raw coefficients q -> 18-q and both carry bits when necessary. This is an arithmetic symmetry for interior columns, not a change to the real head or center. The normalized left tip under G is 8-x, and the front advances one. For x=4, the new normalized tip is again 4. Its predecessor w satisfies 4<=w<=14: if the old predecessor is p !=9, w=18-4-u(p), with u(p)=p-9*[p>9]; if p=9, w=5-l for its incoming low bit l.

Keep the orientation fixed from the post-G row during the subsequent flats. At F1 a missed pop at tip4 means ascending low-in=1; the tip becomes 10. It also means w>=10, or w=9 with ascending bit a=1. Since the high incoming bit at w is 0 (the old tip4 is low), the new predecessor U is
    U=2(w-10)+a  (w>=10),
    U=9          (w=9,a=1).
Thus U<=9. At F2 the tip10, with the opposed high incoming bit 0, becomes 0 or1. To restore normalized tip4 at F3 requires the F2 tip to be 1 and its F3 incoming low bit to be 1: from 0 the only outputs are1,2, and from1 they are3,4. But F2 tip1 requires U=9 and low-in at U=1. Since high-in at U=1 (tip10 is high), the F2 predecessor is then (9+1)%10+(9+1)%10=0. The F3 low bit into the tip is therefore0 and the F3 tip is3, not4. Contradiction.

All these steps keep the gap and the same ordinary fronts, and no step after the first can pop before returning to tip4, since no earlier tip can be4/14. A direct missed-pop recovery following G needs at least four consecutive F clocks. This is stronger than the previous generic three-nonretreat-flat lower bound because the actual G image of the predecessor is constrained. In particular a GFFF epoch cannot perform this reset in isolation.

For a successful four-consecutive-flat, all-nonretreat reset, the fixed-orientation tip sequence is necessarily 4,10,0,1,4 (post-G source then four F). Indeed the alternative F2 tip1 forces F3 tip3 and F4 tip7 or8. From F2 tip0, F3 tip2 produces5 or6 at F4; only F3 tip1 can give4. So the physical orientation flips at G, flips at F1 and F2, and stays at F3 and F4.

## 2. A genuine positive finite family with zero gap debt and one-pair translation

Let L,M>=24, and use exterior-to-center folded word
    P = [10] ++ 0^L ++ [5,3,5,4]
    q = P ++ 9^M ++ complement(reverse(P)); true even width.
Realize pairs by high digit min(9,q_i), low digit max(0,q_i-9). The original positive integer starts9 and ends1, hence is initially nonpalindromic. The genuine calendar is GFFFF GF. Let x0=L+4 be the left tip, y0=x0+M+1 the right tip. Exact trace:
    t   head   x-x0   y-y0    left right   raw center
    0    10      0      0       4    14       -
    1     1      1      0      14     4      16
    2     2      1      0       8    10      14
    3     4      1      0      18     0      10
    4     8      1      0      17     1       2
    5    16      1      0      14     4       6
    6     7      2      0       4    14       -
    7    15      1      1      14     4       -
The normalized last two left coefficients return from [5,4] to [5,4] (at t5 they are [16,4], enabling the GF reset). Both fronts advance one, the gap returns to length M, and the real folded pair count increases by one. This is an exact one-macro *nondepleting gap* identity, not a whole-state return: the deeper normalized suffix changes [3,5,4] -> [11,5,4], and the head changes10 ->15.

Why the identity holds for every L,M>=24: in the reference L=M=24, take cuts 13 (zero stock), x0+1+12 (opposed nine stock), y0+4+12 (eighteen stock). At each of the seven source rows, inserting the corresponding stock coefficient into its cut is a literal self-loop of the full physical FoldedTransducer.State: unchanged low/high carries, unchanged pending high digit on G, same overflow/started, and emit the inserted coefficient. The reference check verifies all 21 loop instances at the three cuts and the final target stock cells. By inserting any additional L-24 zero loops, M-24 nine loops, and L-24 eighteen loops, the entire accepting path (including original true terminal) is unchanged except the inserted symbols in its input/output. Induct through all seven rows. Each inserted pair adds two actual digits, so parity and the original terminal rule are unchanged. This is a finite exact transducer certificate plus the arbitrary-count loop induction, not extrapolation of finite decimal tests. Reference arithmetic and loop checks are in recovery4.py. The opposed gap's interior emits unequal digits 0,9 at each clock (on G use two adjacent source nines), proving all eight rows safe, not just an odd-coefficient proxy. Executed independently on 289 concrete seeds L,M=24..40: 2,023 whole-integer transitions, 2,312 safe rows, 21 exact full-port self-loops, and 38 local G formula inputs checked.

## 3. Exact two-front obstruction to repeating these recovery/reset blocks

Call A a block GFFFF with four nonretreat F clocks restoring normalized left tip4. Call B a block GF with one F pop restoring normalized left tip4 and retreat exactly one ordinary pair. Require one persistent genuine opposed-nine gap, ordinary left/right tips, actual center, and a chronological concatenation of A and B, with infinitely many A. No periodic calendar or width bound assumed. Let a,b count completed A,B blocks from a block boundary.

The actual head at the source of any GFFFF is 10: a growth source9 emits10 and cannot be followed even by F; any growth source>=11 emits at least2, so three subsequent F at least double each time, reaching>=16 and forbidding the fourth F. The head10 emits1 and the four F produce a head in16..18. One intervening GF can reduce that head only to>=14. Therefore **between consecutive A blocks there must be at least two B blocks** in this proposed language. In particular b>=2(a-1) at the end of the a-th A.

The left front moves +1 per A and 0 per B, exactly x=x0+a. The right front y never decreases: G keeps its first off-nine position (its tip swaps high/low category), and F preserves every old nine in the gap, possibly advancing the first off-nine right tip. This follows directly from the original digits A_i=(q_i+l_i)%10, B_i=(q_i+h_(i+1))%10. For right tip z>=10, its ascending incoming carry is0 and B_(y-1)=0, so G emits z-10 at y; for z<=8, ascending incoming is1 and B_(y-1)=9, so it emits z+10. Earlier interior nines remain9. Reflecting and complementing the local F rule gives the same normalized tip rule as on the left.

If the right side also restores normalized tip4 at every B boundary, then on each B its F must advance y at least one: normalized G sends4 to4; a nonretreat F sends4 to8, not4. Hence y>=y0+b. The true pair count is m=m0+floor((epsilon+a+b)/2), epsilon the initial physical width parity. Since y<=m-1, b-a is bounded above by a fixed constant. This contradicts b>=2(a-1) and unbounded a. **No infinite finite-seed trajectory in this A/B stack language can reset both tips at every B, even if their deeper collars are unrelated, their stock lengths vary, and the actual head calendar is nonperiodic.**

In particular complementary-reflected gaps cannot sustain this language. For exact reflected complement q_i=18-q_(s-i) with matched reflected carries over the gap flanks, normalized digits reflect as A_i=9-B_(s-i), B_i=9-A_(s-i). F preserves axis s, G shifts it to s+1. Thus a reflected gap's front sum grows by one per G, and x=x0+a implies y=y0+b. This is incompatible with true center growth for the same reason.

More generally let R=y-y0 be the actual right advance, and let Z count B blocks whose F has zero right advance. Since every other B advances at least one and A never retreats y, R>=b-Z. The true center gives R<=(a+b)/2+C, with a constant C depending only on the initial word. Consequently
    Z >= b-R >= (b-a)/2-C >= a/2-O(1).
So any attempt at this exact A/B language requires linearly many right-side zero-retreat B blocks; these cannot preserve normalized tip4 at both ends. This is an arithmetic lower bound on necessary flank asymmetry, independent of a finite collar search.

## 4. Moving-cut radix-nine charge

For any persistent Opp9 gap with enough stock to take a cut c shared between consecutive rows, define C=sum(q_i:i<c) mod9, sigma=h_c-l_c in {+1,-1}; C does not depend on which cut inside the gap is used, since intervening coefficients are9. On F, telescoping digit equations give C'=2C+h_c-l_c mod9 (l_0=h_0=0). On G the pending digit1 replaces B_(c-1), whose value is0 or9 at a cut with preceding nine; the +1 cancels h_0=1. So in either clock
    C'=2C+sigma (mod9).
Normalized charge R=sigma*C satisfies R'=sigma'*sigma*(2R+1). A flips orientation and has R'=4R mod9 (five-step flux 16-8+4-2-1=9 before final complement). B preserves orientation: R'=4R+1 mod9. Thus a macro A B^k gives R' congruent to R+k mod3. A returning normalized entire prefix with only neutral stock insertions (coefficients0,9,18 or blocks with total0 mod3) needs k divisible by3. In particular the seven-clock physical local top return above cannot be promoted to a neutral entire-prefix return in one macro even disregarding its actual head mismatch.

This is a necessary moving-cut arithmetic relation, not a sufficient existence criterion. It remains valid at unbounded width and does not assume a stationary collar.

## 5. Next constructive gate

The exact GFFFF GF motif improves left drift from the previous -1 to +1 and matches real center speed over this one macro. But autonomous head10 cannot repeat it, and merely appending extra GF resets would force the reflected right side to outrun the center. The needed constructive route is genuinely asymmetric: allow right-side zero-retreat at linearly many GF blocks, with different normalized right tip histories, or insert additional kinds of physical blocks which change the head budget. Charge at both moving cuts can prune algebraic proposed returns without imposing fixed caps. No fixed finite root with all-time closure is established.

No Lean 4.19 or lean4checker executable available in this run; no Lean kernel result claimed, no uncompiled Lean theorem added. Serotine registration again returned AGENT_LIMIT. No Work or Codex. Current main README still says existence open.
