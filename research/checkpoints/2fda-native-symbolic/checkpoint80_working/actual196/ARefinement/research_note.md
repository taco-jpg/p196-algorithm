# Actual196 A follower11: derived same-orbit refinement

## Current result and verification boundary

A new source-only Lean module refines the previously retained A branch of an
overflowing first-palindrome candidate. Its three endpoints:

1. Retain the old actual overflowing predecessor of an A-source and show
   that a complete Blocks word at that same actual index is ShortBlocks.
2. Exclude A follower11 when the next actual addition overflows to a
   palindrome, at source time t >= 3 and positive zero gap m >= 1.
3. Refine the existing first-hit coverage at t >= 104 to A follower0 with a
   complete ShortBlocks predecessor, or the literally unchanged B branch.

This is a derived bridge joining old accepted exact inverse/actual-history
theorems to the new full-word overflow restriction. It is not a new inverse
enumerator, a bounded ancestry assertion or a proof of the decimal196
conjecture. The exact prior-source comparison is preserved separately.

The module has not been compiled. Independent mathematical/source review
is pending. Its new Image/Blocks/Predecessor dependencies remain strict
pending. The first original Image/Earlier121/Blocks run failed on HTTP403
during data restoration, before any target Lean proof stage; that failure
neither verifies nor refutes these sources.

## Exact dependency attribution

The recovered old source
Direct196Overflow.ZeroGapASecondActual.previous_source_prefix already
proves that an actual A-source with a nonempty zero gap has a genuine
overflowing predecessor at the immediately previous orbit index and width
L-1. Its original inverse rows and dead-prefix proof are reused without
recomputation.

The recovered old
Direct196Overflow.ZeroGap196Strong.previous_A_prefix binds the actual
source at t-1 to A.source m 15 when the current target has follower11. It
also supplies the width bound 2*m+10 <= L.

The recovered old
Direct196Overflow.AFirstHitReducedCoverage.actual_first_hit_overflow_gap_coverage
explicitly retains both A followers0 and11. The new final endpoint uses
that statement as its starting point; it does not present its other
coverage work as newly derived.

OverflowPalindromePredecessor.overflow_predecessor_short_blocks is the
new source-only complete-word ingredient. It applies to the actual
mirrored coefficient function and its actual overflow carry, not merely
to a locally compatible prefix or an arbitrary digit realization.

## Same canonical witnesses throughout

At a prospective overflowing palindrome time t+1:

- d is the given canonical word for orbit196(t), at width L.
- e is the old theorem's canonical word for orbit196(t-1), at the same
  width L and actual carry0.
- f is the old actual A-source theorem's canonical word for orbit196(t-2),
  at width L-1 and actual carry1.

representation_next constructs the computed successor of a given
canonical witness. The old accepted canonical_unique theorem identifies
it with the specified next actual orbit word. Both reflected digits are
matched only on the finite canonical interval. The resulting coefficient
equality also transfers the complete carry, so the Blocks predicate is
attached to e itself.

The full-word overflow restriction then yields ShortBlocks for the
complete coefficient word of e. In the follower11 branch the old A-source
prefix places coefficient15 at index m+4 of that very word. ShortBlocks
contains only zero symbols and [5,10,5] blocks, so the same word cannot
contain15. This contradicts follower11 while keeping all indices, widths,
mirrors and carry witnesses correlated.

The final A follower0 result returns e and f, with their original actual
indices and carries, the full finite computed-column relation from f to
e, and ShortBlocks for e. The B alternative is byte-identical to the old
statement, including the complete-word even-gap versus wider-word
alternative.

## Remaining mathematical work

A follower0 is still compatible with the stated ShortBlocks restriction.
The complete B branch remains open. Nonoverflow last steps remain outside
this theorem. No finite spatial grammar is identified with a temporal
ReturningRightCap, and no actual196 orbit entry into a cap family is
assumed.

A strict batch for this source will need the historical A6/Gate12 accepted
dependency objects in addition to the foundation pair and new source
dependencies. This note binds their historical source/object authority;
it does not claim that those old objects are already restored or available
as standalone published Git objects.

## Immutable deliverables

- Source: 0c5e53a74977b0a040d46924cde9bdac99791deb; SHA256 4fd90807e85ad73f64c084ec5393dc8ce3b48cc5f5b4e26509f90dda509a9fde; 12279 bytes.
- Provenance: b4480919b5fb1c09d4eae857b2ca02d5846ef0b6; SHA256 80f19e75009b872f1a4b5e16d064ce56a6cf7102b4e35cbcae10f6c851665c29; 26453 bytes.
- Author source/data audit: 89348441097bc30a4f71dc571d8fa594bafe8c03; SHA256 3c3c2618ab9649fd1728795f4b02e6d7649f02f192516e21eaa89788417a5c4e; 83495 bytes.
- Author audit: 53 text/data checks plus13 explicitly manual source
  inspections, 18 exact API excerpts, ten defining source bodies.
- Declaration inventory: six private helpers, three public endpoints,
  three print-axioms commands.

The author audit is not an independent proof certificate. No native,
Lean, verifier, replay, hydrator, controller, workflow, commit or ref
operation was invoked during this preparation.
