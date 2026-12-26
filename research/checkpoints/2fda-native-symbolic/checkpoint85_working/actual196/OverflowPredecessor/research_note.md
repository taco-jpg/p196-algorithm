# A full-word overflow-entry barrier for the actual196 Blocks language

## Result and status

The new source is `P196.Actual196OverflowPredecessor`, namespace
`OverflowPalindromePredecessor`. It imports only the unchanged
`P196.Actual196OverflowBlocks`.

For one genuine admissible coefficient word q of width L, suppose its
actual addition overflows and its complete computed next coefficient word
belongs to Blocks. Then the next word contains only zero symbols and
[5,10,5] blocks. Every long block [5,15] ++ 9^m ++ [15,5] is excluded,
wherever it would occur in the complete word. Both m and the total number
of blocks are unbounded.

This is an author-audited Lean source, not an executed proof.
Independent source review and strict compilation/replay/endpoint audit
remain pending. The source does not modify the running first batch of
Image, Earlier121 and Blocks.

Source: 68b59ce03a308191f06f4086abdba0ced07a4500
SHA256: c75664ad372ae1ba9d4f1fd7e3966a01b6f0889ed3bc2e621c20b7f07c715410
UTF-8 bytes: 14817
Author audit: 7b126c7968e732fdbdc91a21f08ef8551eae74f8
SHA256: 2ab9019413a438cf8feec97875b117699898e8d62a311102b04918605ebc8f5a
UTF-8 bytes: 49137

## Exact public statements

The first endpoint, `overflow_predecessor_short_blocks`, assumes
`Admissible L q`, the actual clock `carry q L = 1`, and membership of
`word (nextColumns q L) 0 (L+1)` in Blocks. Its conclusion is membership
of this same complete word in ShortBlocks, the grammar with just:

- the empty word;
- a leading zero followed by a ShortBlocks word;
- [5,10,5] followed by a ShortBlocks word.

The second endpoint, `actual196_long_block_entry_no_overflow`, starts from
the given canonical digits d of orbit196(k). If their actual computed
next word is in Blocks and contains15, the preceding clock must be0.
It retains `output (columnSum d L)` as the canonical digits of
orbit196(k+1), at the same width L. No different realization of the word
is substituted.

The third endpoint, `actual196_three_step_overflow_short_blocks`, starts
from the same canonical source at k. If the first addition overflows,
the actual value at k+3 is palindromic, and the final addition's clock
from the computed word at k+2 is1, then the complete coefficient word at
k+1 is ShortBlocks. The intermediate canonical witness is exactly
`extended (columnSum d L) L`, of width L+1.

## Physical argument

The previous source has coefficient q(i-1), forward carry carry(q,i),
and reverse carry carry(q,L-i+1) at scan position i>0. The grammar phase
and these three quantities obey the following invariant:

| Grammar phase | Possible physical ports (coefficient, low carry, high carry) |
|---|---|
| quiet | (0,0,0), (9,1,1) |
| rise | (5,0,0), (14,1,1) |
| fall | (5,0,0), (14,1,1) |
| hold | (9,0,1) |

The next coefficient v=q(i) is at most18. Put
x=carry(q,i+1), y=carry(q,L-i), z=carry(q,L-1-i).
The exact accepted physical APIs give

    x = (v + a) / 10
    y = (v + z) / 10
    w + 10*(x+b) = v + p + a + y,

where (p,a,b) is the previous physical port and w is the actual emitted
coefficient nextColumns(q,L,i). In particular z is the genuine reflected
input carry, not an independently selected bit.

For the seven grammar edges these equations preserve the invariant.
Entering hold through a15 forces (v,x,y)=(9,0,1). A9 from hold preserves
that port. An exit15 would require

    v + y = 16 + 10*x,
    x = v/10, y = (v+z)/10,
    v <= 18, z <= 1,

which is impossible. Therefore an entered hold phase cannot reach the
required final quiet phase in any finite complete grammar walk.

The initial output coefficient is5. The true outer overflow equation
gives q(0)=4 or14. The4 alternative contradicts the accepted small-outer
no-overflow theorem. Thus the initial port is (14,1,1), at position1.

Induction covers the entire remaining computed word. Physical interior
equations are used only for i<L. At i=L, the appended output position is
handled by a singleton grammar walk. The proof never reads q(L) or
carry(q,L+1) as a source value, and does not invent a terminal carry.

## What the result changes

The earlier Blocks theorem gave a necessary complete language before an
overflowing palindrome. GrammarExact established its physical converse.
This successor adds a restriction on a genuine earlier ordinary
addition: an overflowing image cannot enter any long-block component of
that language. The restriction applies to internal blocks as well as the
outermost block.

This is a uniform full-word barrier, not an assertion about a bounded
list of orbit values or a fixed amount of backwards history. It uses the
same q, L and carry function through the entire induction.

## Remaining mathematical gap

The theorem does not exclude ShortBlocks. It also does not exclude
long-block entry after a non-overflowing addition. Those branches still
need actual-orbit constraints. Neither the original decimal196 conjecture
nor a cap-entry theorem follows from this source.

The induction is spatial. No recurrence of spatial grammar states is
promoted to an ordinary-time return, a ReturningRightCaps witness, or an
entry into the eight-bulk cap machinery.

## Comparison with retained earlier work

The exact existing FirstHitReduction source is
0551f3f099748949f28cbc45284078fb1386d64c / e13de0fd567ab9111b38251e0f81d098f80cede41fc4c389dec2a5662df189ac / 6827 bytes.
It already supplies exhaustive final first-hit alternatives, including
the A/B gap prefixes and actual preceding canonical witnesses. This
successor does not restate that frontier or claim a new A/B reduction.

The original A/B dependency acceptance record was inspected and confirms
historical source identities for ZeroGapASecond and ZeroGapBSecond.
Their defining source bodies, and AFirstHitReducedCoverage's body, were
not recovered by the bounded source/history reads. Consequently this
note makes no exhaustive novelty claim against those modules. The
claim being supplied is the precise full-word overflowing-predecessor
restriction above, with a standalone physical proof over the current
Blocks language.

GrammarExact is a74cc17863aefcd1bce393fa7b212cf89ccbf83a / 2fdc12f8b3c3f251584cf0ac554652a78549b88f13b02695777009e02ce684fc;
its separate Root source review76 is
3315e2e12ae03e698a774b0fb8bd1c12862ef465.
It is not a dependency of this successor.

## Source audit and exact dependencies

The author audit binds all16 theorem declarations, all3 public print
endpoints, the single import, and21 exact source/API excerpts. Four
scalar obligations were checked on266 bounded assignments. The seven
edge obligations were checked on456 assignments, retaining28 satisfying
local rows. These are data checks supporting the source audit; they are
not Lean proof execution.

Direct pending dependency:
9a632679f0b4a7b22727623278f4a934e94faac1 / 3eadd84a097705aa635e82089e94824ce0e53bc5d174b796737fa5c5cb9b7e99 / 12822 bytes.

Accepted defining foundation:
8a865176625283648a8a20dd2411ed77670eb0a2 / ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57 / 218799 bytes.

The existing Root65 source review of Image/Earlier121/Blocks and the
accepted foundation source/object authority are reused. No accepted
object was rebuilt or replayed. No helper, native process, Lean command,
workflow, old run, commit or ref was invoked or changed.
