# Audit of the folded-row inverse enumerator

## Result 和 scope

The mathematical transition rules in the published `inverseFoldedRows` routine cover every admissible one-step predecessor of its complete target row, provided enumeration finishes with `truncated = false`. Both nongrowth 和 growth widths, both center parities, the positive outer column, 和 the one-column predecessor case are covered.

The depth-limited search correctly exhausts a finite predecessor tree when it returns no chain with both `cap = false` 和 `truncated = false`. This is a source-level mathematical audit. No Lean completeness theorem or verified depth-9 certificate exists in this packet, 和 no inverse/search function was executed during this audit.

The inspected file is `search_eight_history.js` at `fc23db25156883365ac295f341400f65ceb55260`, Git `b3eebea8018804991cd988ec8c8263201365d42d`, SHA-256 `58d2b0dd8799fb97476ed2b1716e805917b57ead806af45b7e99b2c3ffc8cd6c`, 4,361 bytes. Its top-level call uses depth 8. Any later depth-9 execution must be bound separately.

The target is the entire 30-column row:
`[7,4,9,9,9,1,9,9,9,17,9,6,1,10,4,4,10,1,6,9,17,9,9,9,1,9,9,9,4,7]`.
It matches the root numerical witness's row at new time 8 exactly. A prefix, an orbit with merely equal heads, or an arbitrary actual-196 window is outside this audit's conclusion.

## Accepted model used for comparison

For an admissible predecessor `p` of width `L`, write `c_0=0`, `c_(i+1)=floor((p_i+c_i)/10)`, 和 `d_i=(p_i+c_i)%10`. The retained Foundation defines `DecimalDigits.carry` 和 `output` by these formulas. Its `carry_bounded` gives every relevant carry in `{0,1}`, because every predecessor column is at most 18.

`FoldedDecimal.Admissible` requires positive width, positive outer column, bounds 18, reflection symmetry, 和 an even central column when the width is odd. Values outside the declared width are irrelevant.

The next width is `L` if `c_L=0`, 和 `L+1` if `c_L=1`. Nongrowth target columns are `d_i+d_(L-1-i)`. In growth append the final digit 1: target columns are `D_i+D_(L-i)`, where `D_L=1` 和 `D_i=d_i` below `L`.

Thus a target of length `N` can have only widths `N` 和 `N-1` among admissible predecessors. There is no omitted shrinking-width branch.

## Nongrowth: exact recursion invariant

The routine starts `ng(0,0,0,[])`. At recursion index `i`:

| JavaScript value | Mathematical value |
| --- | --- |
| `a` | `c_i` |
| `b` | `c_(N-i)` |
| `half[j]`, for `j<i` | `p_j=p_(N-1-j)` |

Let `j=N-1-i`, `x=p_i=p_j`, 和 `y=c_j`. The right carry transition is `floor((x+y)/10)=b`. The target equation is `(x+a)%10+(x+y)%10=q_i`. These are exactly the two loop tests. The next state is `a'=floor((x+a)/10)=c_(i+1)`, `b'=y=c_(N-1-i)`.

Every true predecessor follows a loop branch: `x` is in the enumerated column range 和 `y` is a bit. The outer loop starts at 1 only when `i=0`, enforcing positivity.

For even width `N=2m`, recursion stops at `i=m`. The two carries must both equal `c_m`; the test `a===b` is exactly the remaining condition. All target column equations have already been checked.

For odd width `N=2m+1`, enumerate the even central column `x=p_m` in `0,2,...,18`, check `floor((x+a)/10)=b`, 和 check `2*((x+a)%10)=q_m`. At width 1, the explicit rejection of `i===0 && x===0` supplies the positive-outer condition. No center case is omitted.

## Growth: shifted reflection is handled explicitly

Let predecessor width `G=N-1`. The appended digit is 1, so `q_0=p_0%10+1`. The final carry requires `floor((p_0+c_(G-1))/10)=1`.

Initialization enumerates `x=p_0` from 1 through 18 和 `b=c_(G-1)` from 0 through 1, checking these two conditions. It calls `grow(1,floor(x/10),b,[x])`.

At each ordinary recursion index `i`:

| JavaScript value | Mathematical value |
| --- | --- |
| `a` | `c_i` |
| `b` | `c_(G-i)` |
| `prev` | `p_(i-1)=p_(G-i)` |
| proposed `x` | `p_i=p_(G-1-i)` |
| proposed `y` | `c_(G-1-i)` |

The target's reflected output index is `G-i`, not `G-1-i`. Its right output digit is therefore `(prev+b)%10`. The code correctly tests `(x+a)%10+(prev+b)%10=q_i` together with `floor((x+y)/10)=b`. Recursing with `floor((x+a)/10)` 和 `y` preserves the invariant. This shifted reflection is the essential distinction between the growth 和 nongrowth branches.

For even predecessor width `G=2m`, the carries meet at `c_m`, so `a=b`. The target has odd width `2m+1`; its center is twice the output at predecessor position `m`. Symmetry gives `p_m=p_(m-1)=half[m-1]`, hence the remaining test `2*((half[m-1]+a)%10)=q_m`. No predecessor-center parity restriction is needed because `G` is even.

For odd predecessor width `G=2m+1`, enumerate the even central predecessor column `x=p_m`. Its carry transition is `floor((x+a)/10)=b`. The target has even width, with equal middle columns determined by `(x+a)%10+(half[m-1]+b)%10=q_m`. These are the exact terminal tests.

Width `G=1` is handled separately, avoiding an empty-half read. The central/outer column is positive 和 even, overflow requires `floor(x/10)=1`, 和 the special loop checks the resulting two-column target. Width `G=0` is correctly skipped because admissibility requires positive width.

## Reconstruction, deduplication, 和 numerical safety

Each emitted predecessor is reconstructed from its half 和 optional center. The local postcondition checks length, positive outer column, center parity, 和 exact forward equality with the entire target. Column bounds 和 symmetry follow from construction. An unexpected failure throws; it cannot silently produce an exhaustion record.

The forward postcondition supports soundness of emitted rows. Completeness comes from the carry-state argument above; checking outputs alone would not establish it.

Deduplication keys are comma-separated arrays of nonnegative integer columns. Different such finite arrays cannot share a key. Growth is determined by predecessor length relative to the fixed target, so deduplication loses no distinct clock possibility.

All inverse arithmetic is on columns at most 18, carries at most 1, 和 small array indices. JavaScript representation is exact for these integers. No large decimal seed is converted to an inexact Number in this inverse routine.

Target validation requires nonempty symmetric bounded integer rows. It does not explicitly require target outer positivity or center parity. This weakens validation only; it removes no admissible predecessor. The actual fixed target satisfies the required conditions.

## Depth search 和 the meaning of exhaustion

The search state is `(remainingDepth, completeRow)`. It returns a chain immediately at depth 0. At positive depth it enumerates predecessors, searches at depth minus 1, 和 memoizes a state only after its descendants return no witness.

The key includes remaining depth, so the same row at different depths is not incorrectly collapsed. Strictly decreasing depth also prevents cyclic row transitions from causing infinite recursion.

Two independent flags control exhaustiveness:

- `cap` becomes true when the node budget is exceeded.
- `truncated` accumulates all inverse truncation flags.

The inverse conservatively marks truncation when its output count reaches the limit, even if that was the last possible predecessor. This can reject a complete result; it cannot falsely certify completeness.

The literal status `NO_WITNESS_WITHIN_SEARCH` is insufficient alone. Exhaustion additionally requires no chain, `cap=false`, `truncated=false`, the exact target, the intended positive integer depth, 和 authenticated source identity. An exception is not an exhaustion result.

The inspected runner explicitly requests depth 8. Its identity alone does not authenticate a later depth-9 run; that record must preserve the actual call parameters 和 completion flags.

## Lean boundary

The smallest reusable mathematical obligation is one-step coverage: every admissible actual predecessor of a complete successor row lies in a finite predecessor cover. The two recursion invariants above supply that lemma. Soundness of the cover is optional for exclusion; a superset suffices.

A finite depth-labelled graph certificate can then show that every covered predecessor of every listed state is another listed state at one lower depth, while no depth-0 state is present. Induction yields the exact full-row no-nine-ancestors theorem. The separate proposal document states the required record fields 和 theorem shape.

That prospective theorem concerns the exact complete 30-column target only. It neither contradicts the 8-ancestor witness nor excludes a different full row with the same 11-column prefix, heads, cuts, or future clock. The EightAncestor source packet is unchanged.

## Actual depth-9 certificate readback

The actual depth-9 packet was subsequently read in full at `cf257f943eea29793e77d7adac6c4c89fd48fd8b`, prefix `research/checkpoints/serotine95-fixed-q-nine-history`.

`CERTIFICATE.json` is 297,093 bytes, Git `67127e825a3297f37bb29781baf911de10caa59a`, SHA-256 `d2c4a4ea3153f0e2e28ad833044cdc62cd4274b044a16365e5c9c477e112e445`. The generator's entire inverse function is byte-identical to the inspected eight-history inverse. Its graph builder has no global node cap, rejects truncated inverse output, 和 deduplicates by remaining depth plus complete row.

Independent checks of the stored graph passed 13 structural/source-binding conditions 和 all 585 stored one-step forward equations. All 586 node rows are admissible, all stored edges lower remaining depth by one, growth labels equal the actual outer carry, all nodes are reachable from the exact root, 和 the recorded statistics match:

| Remaining depth | States | Stored edges | Empty predecessor lists | Width range |
| --- | --- | --- | --- | --- |
| 9 | 1 | 19 | 0 | 30–30 |
| 8 | 19 | 284 | 1 | 30–30 |
| 7 | 284 | 52 | 240 | 29–30 |
| 6 | 52 | 53 | 14 | 29–29 |
| 5 | 53 | 93 | 30 | 29–29 |
| 4 | 93 | 44 | 57 | 28–29 |
| 3 | 44 | 28 | 17 | 28–28 |
| 2 | 28 | 12 | 16 | 28–28 |
| 1 | 12 | 0 | 12 | 28–28 |

No depth-0 node exists. All 12 remaining-depth-1 nodes have empty stored predecessor lists. SEARCH_RESULT binds depth 9, the same target, no chain, no cap, 和 no truncation.

These checks validate stored edges 和 structure; they do not prove completeness of each predecessor list. The missing assurance is the Lean one-step completeness lemma plus local certificate checking described separately. The reported 13,749 local recursion states were preserved as a producer statistic, not recomputed. No inverse/search/generator invocation occurred during this audit.

The review does not invest in a full Lean graph replay. That separate task would require a mathematical obligation for this exact complete Q; it cannot be justified merely by a claim about Q's 11-column prefix.
