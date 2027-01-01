# Opp9 stack recovery and autonomous-head budget

2026-12-31 Pacific. **Exact paper argument plus direct decimal replay. Not a Lean-kernel certificate, not a decimal Lychrel existence proof.** This is distinct from a bounded cap scan: the first result applies to an arbitrary finite stock, arbitrarily many clocks and an arbitrary genuine head calendar, under the persistent opposite-port gap hypothesis.

## 1. Autonomous head excess forces nonretreat clocks

Use the original folded raw pair coefficients q, in exterior-to-center order. See ../../../lean/P196/FoldedCarryTransducer/Definitions.lean. Write F for no leading carry, G for genuine growth. The exact outer recurrence, with b the incoming high carry bit, is

    F: q0'=2q0+b, q0+b<=9
    G: q0'=q0 mod 10+1, q0+b>=10.

Here 1<=q0<=18. The entire argument below uses only this necessary genuine head recurrence; it does not independently choose b and claim a realized orbit.

Partition an infinite calendar after its initial partial run into maximal blocks G^k F^f. Infinitely many G occur since n+rev(n)>n for every positive n, and bounded digit length permits only finitely many such increases. Every G run has k in {1,2,3}: q0=9 with growth is followed by q0=10 then 1; q0=18 with growth is followed by 9 and either stops or makes the additional two G; all other growth heads output 1..8 immediately. In every block f>=1, and if k>=2 its growth run ends at q0=1 and f>=3 because two flat steps give q0<=7. Consequently f-k>=0 for each complete block.

**Rigidity of bounded excess.** If F(T)-G(T) is bounded above at complete block boundaries, only finitely many blocks have positive f-k. Zero-excess blocks are (k,f)=(1,1) or (3,3). The latter starts q0=18, ends after three F at q0<=15. In a tail of zero-excess blocks, a next starting q0=9 requires a positive-excess double-G block. For q0 in 10..15, a single GF block sends q0 to 2q0-18+b<=q0-2; thus finitely many further zero-excess blocks force a positive-excess block. A (3,3) block cannot occur in the zero-excess tail. All remaining blocks are GF. A single-GF head q0 in 10..17 changes by q0-18+b<=0; q0=18 gives q0'=18 because the F at 9 requires b=0. Hence the eventual constant growth head is 17 or 18.

Now track the left endpoint x of one persistent opposite-carry 9 gap in the ordinary folded coordinates (the right front of the stock to its left). Require the gap to remain genuinely separated, so that the local opposite-port right-front rules apply at every clock. G advances x by exactly one; F retreats it by r>=0. Let N0(T) count flats with r=0 and E(T)=sum over flats of max(r-1,0). Then the exact integer ledger is

    x(T)=x(0)+G(T)-F(T)+N0(T)-E(T).

Since x(T)>=0, N0(T)>=F(T)-G(T)+E(T)-x(0). Also x(T) is bounded above by the actual pair count m(0)+floor((epsilon+G(T))/2).

**Theorem.** Every infinite trajectory with a persistent such gap and only finitely many nonretreat flats must eventually have the GF calendar, eventual growth head 17 or 18, and exactly one retreat at every sufficiently late flat.

Proof: bounded N0 forces bounded F-G at block boundaries, giving head rigidity. At those boundaries F-G is bounded below by a constant (sum of nonnegative block excesses, up to the initial incomplete block). The same ledger therefore bounds E, a nonnegative nondecreasing integer. This proves eventual absence of extra pops. No stationary cap, stock period, spatial width bound, or carry approximation was used.

Thus a genuinely variable autonomous-head stack cannot be sustained solely by ordered positive retreats at every F, even arbitrarily long or irregular retreats. It needs infinitely many nonretreat F clocks. This does not rule out the requested recovery mechanism with such clocks, or contact/renewal that changes the tracked gap.

## 2. Exact top-stack regeneration constraints

Complement all local raw coefficients by q->18-q and both carry bits by e->1-e whenever necessary to orient the last nonnine x to 0..8. The right tail is 9 with ports (0,1). This is a local arithmetic symmetry, not a transformation of the actual leading digit or a free choice of physical clock.

In normalized coordinates the front tip transforms under G as x->8-x. In particular x=4 is a fixed normalized tip. Let p be its immediate predecessor. After a G and renormalization, the new predecessor is

    p'=14-p          if 0<=p<=8
    p'=23-p          if 10<=p<=18
    p'=5-l           if p=9 (l the actual ascending bit into that 9).

Derivation: the new front at the next nine is 14 before complement; at the old front the low output is 4+lowIn and the high digit from p is p mod10 for p!=9, or 9 for p=9. The result follows by complementing their sum. More generally for adjacent nonnine normalized stack cells v_(d-1),v_d at distances from tip, the new cell at distance d>=1 is 18-u(v_(d-1))-u(v_d), where u(z)=z-9*[z>9]. This includes both carries and the G one-column offset; it is invalid across a 9 without the actual incoming bit.

A single F pop returning to a normalized tip 4 requires p=2 or 7 and ascending bit into p equal to zero. Indeed F changes the tip 4 into 9 exactly when its low-in is zero; if p is an ordinary low coefficient its output is 2p+lowIn(p), since the next coefficient is the low 4. This must be 4 or14. If p=9 the output is 18, not 4/14. Thus a single-pop reset following at least one G requires p=7 immediately before the flat: 2 is absent from the G image. The only G-preimages of 7 are 7 and16, and 16 is absent from the G image. Consequently such a G-run must start with p in {7,16}, with p=7 after its first G. This is an exact ordered stack restriction independent of run length and deeper material, not a finite cap search.

For a nonretreat F at normalized x=4, the incoming low bit must be 1, producing 10 and hence normalized tip 8. Between flats, G only exchanges x and 8-x. For general normalized x, a nonretreat F produces y=2x+1+l and normalized tip min(y,18-y). From x=8 or0 the next F can only give normalized 0,1,2; G only adds the possibilities 8,7,6. Therefore after the missed pop at x=4 at least two more nonretreat flats are needed before the tip can again be 4 (or before a pop is possible). In particular every such missed-pop recovery consumes at least three nonretreat flats. The last returning F requires x=1 or6 and low-in 1. This does not constrain a multi-pop step which directly creates a different tip.

## 3. Exact variable-clock recovery and two single-pop resets

Let L,M>=24. Construct the even-width folded word

    P = [1] ++ 0^L ++ [8,2,10,17,4]
    q = P ++ 9^M ++ complement(reverse(P)).

Realize as a positive integer by splitting each pair coefficient z into high digit max(0,z-9) and low digit z-high, except outer coefficient 1 is split as high 1, low 0. Read high digits followed by reversed low digits. This is a concrete family of finite decimal integers, not an infinite word. No palindrome initially since outer coefficient is odd.

The exact genuine calendar is FFFF G F G F, with the following trace (x0=L+5; gap denotes number of consecutive nines between the two facing nonnine tips; center is raw twice the actual middle digit, '-' means even width).

    t  q0  x-x0  gap-M  left right center
    0   1    0      0      4   14    -
    1   2    0      0     10    8    -
    2   4    0      0      1   17    -
    3   8    0      0      4   14    -
    4  16   -1      2      4   14    -
    5   7    0      1     14    4    4
    6  14   -1      3      4   14   10
    7   5    0      2     14    4    -
    8  11   -1      4      4   14    -

The head and actual center determine the single physical clock, not a prescribed local mask. The first three flats restore the tip via 4->10->1->4, and the fourth flat retreats once, with terminal left stack [16,4]. The next GF resets to [15,7,4]. The next GF resets the tip once more but leaves [8,4], not an admissible next single-pop resetting G-run. For example the exact four-cell left-tail computation through the four F clocks is

    [2,10,17,4] -> [5,1,15,10] -> [11,3,11,1]
                  -> [3,8,2,4] -> [6,16,4,9].

The preceding 8 supplies the necessary ascending-bit sequence, and after the four F clocks the next predecessor is 10, so the six-clock left tail is exactly [15,7,4]. Full traces are checked by recovery.py. For all sufficiently long L,M the trace is independent of the lengths: the zero and eighteen guards reset both carries at each cell and erode by at most one cell per side per physical clock; the two 9-gap ports are opposite by the displayed tip categories. The eight-clock finite local calculation thus retains actual guard cells at every stage (L,M>=24 is ample), and the even/odd terminal update uses the actual center, not a virtual one. Each step has an interior opposite-port pair of nines, whose two emitted digits are 0 and9 (for G, take both adjacent input cells within the gap), so every displayed physical row is nonpalindromic. This is an exact finite-length family identity, not an all-time inference from arbitrarily long finite buffers.

Independent replay of folded normalization and direct integer n+reverse(n) on L,M=24..40 gives 289 concrete seeds, 2312 steps, 2601 nonpalindromic rows, all exact. The source checks the full folded word and true center, not merely the local table.

## 4. Remaining gate

This motif pays a three-flat recovery cost and creates a net four extra nines in two growths, but its left front retreats one pair and the final penultimate 8 is not G-ready. Repeating it by fiat would consume a finite left stock and misstate the actual head. The required next mechanism is a coupled restoration of the [7 or16,4] G-ready top with nonnegative left-front displacement, a nondepleting center-facing gap, and the head's required recovery clocks; alternatively, allow a genuine multi-pop contact that regenerates the stock. The exact ledger explains why a pure all-flat-positive-pop strategy cannot achieve this under a variable calendar.

No existence result. No finite-only evidence promoted to an infinite proof. Lean 4.19 and official checker are not installed in this execution environment; no uncompiled Lean theorem or changed definition was introduced. Serotine join returned AGENT_LIMIT; no private-workspace post was possible.
