# SAME-source predecessor of 9,0,4

Status: complete excluded Lean source; native verification pending. No native/replay/ref action occurred. This is a necessary local restriction, not a predecessor-existence or original196-occurrence result.

## Exact deliverable

Module: P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor.
Sole import: P196.Foundations.LychrelDigitSums.
Source Git blob: 26ea0f690a6d8875499922414fc7e2f3cbdfa939 (5,115 bytes).
Substantive scalar partial: 23b62a5dbe82edc2b428df329238f78286a98dc1 (1,640 bytes).
Public type record: a4c3ef5685512bdf850ca455eccce8d5f31cf3c7.
Bounded prior-work/API record: 732a23ff01b53f922d516f5b397b50999f5b4ed2.
One audit: nine_zero_four_predecessor_entry.

The scalar partial's complete declaration prefix is byte-identical in the full source. There is no finite lookup table, inverse graph, orbit search, or new neutral-run grammar.

## Full public interface

    theorem nine_zero_four_predecessor_entry
        (b : Nat → Nat) (L : Nat)
        (hb : Admissible L b) (hL : 3 ≤ L)
        (h0 : nextColumns b L 0 = 9)
        (h1 : nextColumns b L 1 = 0)
        (h2 : nextColumns b L 2 = 4) :
        NineZeroFourEntry b L

Here the public predicate expands to:

    carry b L = 0 ∧
    b 0 = 4 ∧ b 1 = 10 ∧ b 2 = 1 ∧
    carry b 1 = 0 ∧ carry b 2 = 1 ∧ carry b 3 = 0 ∧
    carry b (L-1) = 1 ∧
    carry b (L-2) = 0 ∧
    carry b (L-3) = 1

The output coefficients, both carry streams, source bounds, finite symmetry 和 width all refer to this exact b,L. No independent inlet variables occur in the public premise. The right three cuts are actual reflected positions, not an arbitrary backward carry stream.

## Why a preceding growth is impossible

Let A=b0, h=carry b(L-1), l=carry b1. Admissibility bounds A≤18, h≤1. If the actual terminal carry is1, the existing folded_carry_transition at0 gives

    (A+h)/10 = 1.

The existing next_column_overflow_outer gives

    9+10*l = A+1.

These two equations force A=18 和 l=1. The delayed high output at successor column1 is supplied by the existing folded_delay_update at0:

    extended b L(L-1) = (18+h)%10.

Consequently the actual successor's second coefficient is

    (b1+1)%10 + (18+h)%10,

which cannot equal0 because h is0 or1 和 its second summand is8 or9. This argument uses the overflow reflection shift L-i, not the nongrowth reflection L-1-i. It is why the second output0 matters: the first output9 alone does not exclude a growth source.

## Exact nongrowth entry

After the growth branch is contradicted, the actual terminal carry is0. The existing folded carry/emission equations then determine the three columns sequentially.

At column0, with h1=carry b(L-1):

    (b0+h1)/10 = 0,
    b0%10+(b0+h1)%10 = 9.

The coefficient bound b0≤18 和 bit bound h1≤1 force b0=4,h1=1. The actual forward recurrence gives carry b1=0.

At column1, with h2=carry b(L-2), the prior reflected cut is already1:

    (b1+h2)/10 = 1,
    b1%10+(b1+h2)%10 = 0.

These force b1=10,h2=0. The actual forward recurrence gives carry b2=1.

At column2, with h3=carry b(L-3), the prior reflected cut is0:

    (b2+h3)/10 = 0,
    (b2+1)%10+(b2+h3)%10 = 4.

These force b2=1,h3=1. The actual forward recurrence gives carry b3=0.

Thus the cut after these three coefficients has actual low/high pair(0,1). Five narrow private scalar proofs use only two or three Nat parameters; the remaining proof instantiates public Foundation equations. The proof does not assume the word is long enough to avoid reflected overlap. If a small L makes these conclusions collide with symmetry or carry identity, the necessary theorem remains valid without introducing an extra width premise.

## Bounded prior-work inspection

The lookup is bounded to the exact inspected source snapshot12dc1755e0a2c2ae3a585de7df88a44a18bb52bf, named saved research sources, issue481 pages23/24, 和 the current root90 comment8045203297. It is not a global novelty or exhaustive ownership claim.

1. Root's earlier-ancestor draftf47ef8ea7a231805fe9d543fd7bb21c06b80b230 already proves the separate local18,0,9→9,0,4 entry 和 consumes the existing NeutralRunInverse Route for its following9 strip. That draft remains native-pending. No part of its Route/phase/cycle theorem is re-proved or imported by this new module.
2. NeutralRunInverse source9394114b2aa52e7be3defef1d190c6ed8853aa99 exposes neutral_cell, Route, neutral_ports_iff, route_strip 和 route_phase. Those are the existing emitted-nine grammar. The new result only fixes the literal three-column entry across9,0,4.
3. PrefixK45.NewK4 entries06 contains904x ranks, but ancestry_06 和 no_196_06 require PalStartsL on a palindrome numeral. An admissible folded pairword whose coefficients begin9,0,4 does not provide that premise. No palindrome rank is applied.
4. PaperX07Predecessors.Certificates contains a signed Prefix tuple[3,9,0,4] in one fixed finite inverse layer. That is not this Nat-source local theorem.
5. U5Interface.ThirdColumn requires its separate124-phase ColumnStep interface; the textual9,0,4 match was embedded in a numeric table. Sprint.Agent05.Sharp is a literal witness catalog. Neither inspected declaration list supplied the exact arbitrary-source endpoint.
6. Default-branch searches for nine_zero_four returned no result. The literal searches were capped, so their negative result is only a bounded absence. Existing actual_zero_nine_zero results concern0,9,0, a different sequence.

The exact search result paths, source hashes, reused Foundation signatures 和 inspected ownership pointers are retained in the prior-work/API record.

## Mathematical relevance 和 limits

The existing earlier-ancestor result identifies a SAME supplied row a with prefix9,0,4. If the caller supplies its actual admissible predecessor b with finite equality nextColumns b L=a on that width, the three required output equalities follow at indices0,1,2. The new theorem then selects the nongrowth branch of that edge 和 fixes prefix4,10,1 plus all six cuts.

This does not infer an ancestor merely from admissibility of a. It does not assert that b exists, construct an orbit, supply an age bound, prove a complete inverse grammar, or exclude the surviving branch. It is an additional exact constraint available to the caller's supplied history. Root retains actual-history composition, publication, native scheduling 和 any later direction.

## Verification state

All written source/API/lookup artifacts received exact remote readbacks. The full source has no sorry, axiom declaration, native_decide, external computation, or opaque finite certificate. The only #print command targets the one public theorem. Independent source/API review PASS204560fb7658ee21e8d748e64f3509f966eb0a8a completed13 bounded checks on the exact unchanged source. No correction was requested. No Lean execution or official acceptance is claimed.

The original pending PrefixStructure controller remains unchanged. Its final full independent PASS is d9db1948924d1b262080b7f79dbdbbfe87a877ad. The metadata-only reviewed index06fdd5ed0d0c8082c97e0b511110e6a8a2baa14e 和 notes90fed4e4a829c35c92fbf83c8a6b501cf2d0d670 supersede only review-pending labels; all seven controller code/manifest blobs remain identical 和 all future parent/base guards remain null.
