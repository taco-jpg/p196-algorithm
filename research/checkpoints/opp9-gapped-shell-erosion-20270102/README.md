# Exact gapped nine-shell preimages and calendar-weighted zero erosion

2027-01-02 Pacific. Original paper results and executed numerical audit; the six local scalar arithmetic lemmas are now independently Lean/kernel verified. The arbitrary-gapped physical family and calendar-weighted erosion argument remain paper proofs. No existence proof. Read the original stack-head-budget README/recovery and flat-nine-shell checkpoint on main; compared main against 607bf484 (60 intervening commits at comparison, file listing capped at 300, no Opp9 path in returned subset). Native local-stack learning not repeated.

## Complete classification of flat all-nine blocks

A coefficient q in 0..18 with ascending and descending input bits l,h emits 9 under F iff q is 4,9,14 and l+h=1. This follows by considering q=9 separately, and otherwise writing q=10c+r, r in 0..8: the output is 2r+l+h, so r=4 and l+h=1.

Let a nonempty block be a word on 4,9,14, with external incoming bits L,H. Delete the nines and record the strict carry categories s1,...,sr (4 gives 0,14 gives 1), extending s0=L, s_(r+1)=H. The block emits only nines iff:

* at every strict cell i, s_(i-1)+s_(i+1)=1;
* at every nonempty intervening nine gap i (including the end gaps), s_i+s_(i+1)=1.

For r=0 the condition is just L+H=1. Proof: a strict cell resets either outgoing carry to its category, whereas a nine transmits each incoming carry. Thus the inputs at strict cells and throughout gaps are exactly the displayed neighboring categories; apply the scalar equivalence at each cell. In particular the strict subsequence is a segment of a four-periodic category sequence, but nine-gap sizes at complementary transitions are arbitrary. Equal-category transitions cannot contain even a single nine. This is a complete arbitrary-length classification, not a bounded cap scan.

## Independently gapped two-sided FG family

Take j>=1, arbitrary anti-reflected W, m=1 or2, k,z>=0. Let L be obtained by inserting any number of nines into [4,4,14,14]^k at allowed complementary slots for external bits (1,0), and R obtained by inserting nines into [4,4,14,14]^z [4]^m at allowed complementary slots for bits (1,m-1). Require |L|=|R|=j. Source:
    q=[8,13] ++ L ++ [2] ++ W ++ [16] ++ R
    c=6 if m=1, 16 otherwise.
The strict carry chain satisfies the classification: L transmits/reset outputs toward exterior and core to 0,1; R outputs toward core and center both 0 (first and last strict are 4). If L is empty of strict cells, the opposite ports transmit to the same required outputs. The core has the same complementary ports as the previous shell proof. Thus F yields [17,6] ++ 9^j ++ V ++ 9^j, c=12, where V is the identical anti-reflected core output as in the earlier shell theorem. Then the previous exact genuine G applies, yielding [8,14] ++ U, even width, U anti-reflected, |U|=2j+|V|+1, first j entries [15] ++ 18^(j-1), last j entries 0^(j-1) ++ [3]. Both clocks and the initial row are nonpalindromic by the same leading/last digits as the earlier family. In particular for fixed j,W all these choices coalesce after F; they give more preimages, NOT new future orbits.

Example (both shells nonuniform), j=7, W=[9], m=1:
    L=[9,4,4,9,14,14,9], R=[9,4,4,9,14,14,4]
    899449999299944999430550000700055000040
    -> 939450549306945054465549450693054945038
    -> 1769999999703000000030000000296999999977.

## New obstruction to bounded-time deep-shell replenishment

Start at the genuine FG output above, of folded length M, with a zero block at inclusive indices [a,b]=[M-j,M-2], j>=2. An F preserves every zero strictly inside a zero interval [a,b]: at each such position both input bits are zero because the adjacent zero coefficients reset carries. A G preserves zeros at all indices a+1 through b: the ascending emitted digit at i uses the zero at i-1 to reset its incoming bit, and the descending digit at i-1 uses the zero at i to reset its incoming bit. The original G delay is exactly this shift. This uses actual carries, not externally chosen clocks. Therefore after t subsequent clocks with F(t) flats, induction gives an exact zero interval [a+t,b-F(t)] whenever t+F(t)<j-1. Intervals remain valid throughout the induction since t+F(t) is increasing. Folded length grows by at most G(t); hence the rightmost certified zero has distance at most 1+F(t)+G(t)=1+t from the last coefficient.

If t+F(t)<j-1, then t<=j-2 and the rightmost certified zero is within the last j coefficients. A renewed gapped source with shell width j'>=j would have only 4,9,14 in its last j coefficients, a contradiction. Thus any nondepleting return to this shell class necessarily pays
    t+F(t) >= j-1.
In particular no fixed finite calendar can regenerate arbitrary depth at the same or greater shell width; at least ceil((j-1)/2) clocks are necessary. This also excludes arbitrary gapped variants as an escape from the deep-shell erosion obstruction. It does not exclude width-dependent return time or another moving stock language. It is not a theorem about all reverse-add orbits.

## Verification

Executed Python: 76 local emission cases, 39,360 word/port classifications (sum 3^j * 4 for j=1..8), 20,000 independent random gapped families (40,000 literal decimal transitions, 60,000 nonpalindromic rows), and 27,169 genuine clock zero-erosion checks on 1,000 additional families. No finite-only inference used in the arbitrary-length classification or obstruction. The original author's local runtime lacked Lean/lake. The repaired [GappedShell.lean](GappedShell.lean), exact Git blob `ee82777c6f1f2b8d44425221fb48306e275927d1`, preserves all six original statements, imports the original `P196.FoldedCarryTransducer.Definitions`, and passes independent strict Lean 4.19.0 (`-t 0`, warnings as errors) replay and root official `lean4checker` (six endpoints, exit 0). `flatNineIff` uses only `propext`, `Classical.choice`, and `Quot.sound`; `strictReset`, `nineTransmit`, and `zeroReset` use only `propext` and `Quot.sound`; `flatInteriorZero` and `growInteriorZero` use no axioms. These are local scalar arithmetic statements, not a formal proof of the arbitrary-gapped physical concatenation, the true-width zero-interval induction, or the conditional erosion bound. Those arguments remain independently reviewed paper mathematics. Serotine returned AGENT_LIMIT. No Work or Codex. Remaining gate: regeneration with a depth-dependent head/center calendar or a new moving architecture not annihilated into inert homogeneous stock. No verified Lychrel seed.
