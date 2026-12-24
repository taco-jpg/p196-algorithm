# Incoming1110 low-flank nine-runs

## Verification status

Complete inactive Lean source, not compiled or kernel-replayed in this task.
The source contains two public theorems, no placeholder proof, no added axiom,
和 no native evaluation. The final axiom prints are audit requests, not
executed audits. The parent owns the separate native gate.

Source: `Incoming1110LowRuns.lean.txt`.
Bytes: 7906.
SHA256: `e635a31a53552e6f8bcbf893356c255ccad03bd0cb1215772dd040a2bedb0413`.

## Exact obligation

`Direct196Nongrowth.incoming1110_low_nine_length` assumes one complete
`Admissible L r`, its literal overflow `carry r L = 1`, the complete
`Original110Grammar (nextColumns r L) (L + 1)`, an internal maximal
source nine-run `[a,b)`, 和 both literal flanks below nine. It concludes
`b ≤ a + 2`.

There is no independently selected intermediate word, carry port, first-hit
hypothesis, or finite bound on source width. This is a necessary full-word
restriction for the incoming1110 branch; it is not orbit196 avoidance or a
complete characterization of that branch.

## Reusable boundary endpoint

The refactor adds `Direct196Nongrowth.incoming1110_zero_left_boundary`
before the length theorem. Its exact additional hypotheses are
`hlen : a + 1 < b`, `hzero : r (a - 1) = 0`, 和 `hh : r b < 9`,
under the same admissibility, literal first overflow, original110 successor
grammar, 和 internal maximal-run context. Its conclusion is

```lean
nextColumns (nextColumns r L) (L + 1) (a + 1) = 8
```

Only the first interior original-nine position is needed for this endpoint.
It yields q(a + 1) = 18, which fixes the right endpoint of the actual
q-nine run through a. The remainder of the contact argument uses no
third original-nine position. Thus the endpoint applies to a double run
without strengthening its length hypothesis.

The existing length theorem now invokes this named boundary endpoint
after establishing the original zero left flank. Reflection 和 the
separate low-flank double-run classification remain owned by the parent.

The original 6419-byte source remains preserved in
`history/Incoming1110LowRuns_before_boundary_refactor.lean.txt`,
SHA256 `fd443f0b767233361f4c2ba44cd92abdc8b82b40d28cffe33422d0d036f2df94`.
The prior full source 和 notes are retained in toolstore as well.

## Proof content

Write q for the actual first successor 和 t for its actual successor.
The imported source-language equivalence establishes the actual overflow of
q 和 the complete local grammar of t. Its header also gives q(1) ≥ 10.

Assume a + 2 < b. The accepted original nine-run emission theorem gives

- q(a) = 9 + r(a - 1);
- q(a + 1) = q(a + 2) = 18.

The accepted reset-pair identity gives t(a + 2) = 18. If the original left
flank u = r(a - 1) were positive, it would give t(a + 1) = 9 + u.
The adjacent nonnine clause of the complete local grammar would then require
u + 9 ≤ 9. Consequently u = 0. Positivity of the physical exterior source
coefficient excludes a = 1, so a ≥ 2.

Now q(a) = 9. Select its actual maximal q-nine run [c,d) using the existing
maximal-run theorem. The value q(a + 1) = 18 forces d = a + 1.
The actual high coefficient q(1) excludes c = 0, so this run is internal.

The accepted eighteen/nine contact theorem, applied to this actual q run
和 its right eighteen flank, forces a singleton 和 left flank zero or
eighteen. Thus c = a. The actual overflow emission from the original r at
a - 1 has first summand carry(r,a - 1) ≤ 1 because r(a - 1) = 0,
和 second summand below ten. Hence q(a - 1) ≤ 10, excluding eighteen.
Therefore q(a - 1) = 0.

The accepted right-boundary identity for the q singleton with flanks
(0,18) gives t(a + 1) = 8. Together with t(a + 2) = 18, the adjacent
nonnine clause now demands base(8) + base(18) = 17 ≤ 9, a contradiction.

## Reused proof dependencies

Direct imports are accepted32 modules:

- `P196.Direct196Nongrowth.OriginalSourceGrammar`;
- `P196.Direct196Nongrowth.SourceNineContacts`.

The proof uses their existing imported endpoints:
`NormalizationBridge.admissible_next`,
`overflow_successor_local_iff_original`,
`nine_run_original_overflow_emission`,
`overflow_reset_pair`,
`maximal_run_exists`,
`overflow_before_small_grammar_eighteen_nine_contact`,
`next_overflow_pos`,
`carry_bounded`, 和 `nine_overflow_boundaries`.

The neutral recurrence, carry propagation, contact classification, 和
maximal-run existence are not reproved. The separate mixed-flank source
remains owned by frontier_audit.

## Physical-index review

The contradiction assumption gives a + 2 < b < L. Both reset-pair uses
therefore lie strictly inside the actual width-(L + 1) successor.
The only predecessor emission at a - 1 is used after a ≥ 2 is established.
The selected q run has c > 0 和 d = a + 1 < L + 1. Both grammar tests occur
at a + 2 < (L + 1) + 1. No out-of-range coefficient equality is asserted.
The proof covers the a = 1 edge by an explicit contradiction 和 permits
b = L - 1; no even-width assumption occurs.

## Native gate obligations

Elaboration, kernel replay, 和 the final axiom audit remain pending.
No native proof process, source-tree activation, publication, or ref update
was performed here. The complete proof source is preserved alongside these
notes, not merely described by them.

