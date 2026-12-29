# All-time exclusion of the complete [5,4,15] prefix on the 196 orbit

**Checked result:** for every natural time t and every supplied canonical decimal
row p of orbit 196 t, its mirrored digit-sum coefficients do not begin [5,4,15].
The theorem places no restrictions on later columns and assumes no growth mode.
P196 remains unresolved. The result removes the P5 alternatives in the active
M/O ancestry reduction; it does not remove the separate P9 alternatives or all
global first-palindrome cases.

## Exact strongest theorem

Import `P5AllTimePrefix196` and use
`P196.Direct196Nongrowth.P5AllTimePrefix196.decimal196_all_time_no_five_four_fifteen`.
Its complete type is:

```lean
(t : Nat) (p : Nat → Nat) (L : Nat)
(hp : Canonical (orbit 196 t) p L) :
¬ DecimalPrefixObstruction.Prefix (columnSum p L) L 5 4 15
```

The original project definitions of orbit, Canonical, columnSum, and Prefix
are retained. In particular these three numbers are mirrored sums of decimal
digits, not decimal digits of the orbit value. Source blob
`c585e881bfdb5dc11cb9254d0e3428b28034febc`; compiled object blob
`e623a19c254c456c681445b803431e8d7bf12976`.

## Proof and reuse

The first-three inverse modules remove the fourth/fifth-column restrictions
from the prior P5/Q classifiers. Every [14,9,5] output has the same nongrowing
[7,4,12] predecessor. A growing [5,4,15] output has the same [14,9,5]
predecessor. The already checked [7,4,12] exclusion after age3 therefore excludes
[14,9,5] after age4. Researcher436's accepted incoming-growth theorem supplies
actual growth for any positive-seed [5,4,15] row after age3, so the whole prefix
is excluded after age5 for every positive starting integer.

For literal196 at t<=4, the accepted `DecimalWidthGrowth.numeric196_width_bounds`
gives width at most5. The proposed prefix requires width at least5; at width5
its middle coefficient would be15, contradicting the even middle coefficient
of an actual canonical decimal row. No finite orbit was recomputed. Splitting
at age5 gives the all-time result while retaining exactly the caller's p and L.

## Verification

The four added modules passed Lean4.19 compilation, official same-object
kernel replay, full imported statement/axiom audits, and independent statement
review. Every failed or interrupted attempt is preserved. The first-three
raw proof had one local arithmetic-context repair; an external SIGKILL during
compilation and another during replay were resolved with one Lean worker.
Successful objects were unchanged through replay and audit. Axiom sets are
subsets of `propext`, `Classical.choice`, and `Quot.sound`; there is no sorry,
admit, custom axiom, native_decide, or kernel bypass. Accepted providers were
not compiled or replayed again.

`p5_prefix/` contains both general first-three modules and all five endpoint
audits. `p5_alltime/` contains the early196 lemma and all-time two-tail result.
`p5_alltime_prefix/` contains the strongest all-time composition and its full
audit. `early196_intake/` records the accepted width/parity APIs that prevented
duplicating prior finite-orbit work. The original earlier P5 packages and their
objects remain present. The superseded checkpoint004 overview is in history.

The exact original compiled objects are encoded for transport. See
`checkpoint005_object_transport.json` for the four new objects and encoding
types. Base64 then XZ or Gzip recovers each object byte for byte. Nested native
manifests retain the actual original execution paths and are not new execution
claims. The root `MANIFEST.json` binds the current published files, excluding
itself, and its identity is in the external publication receipt.

## Integration and continuation

This checkpoint is published through draft PR508 on the existing temporary
research branch. Canonical source-tree integration and the full repository gate
remain organizer301's scope. The documentation-language CI repair is tracked
separately and preserves frozen original reviews with English reading copies.

Researcher179 retains the full M-high-to-P9 consumer: the new all-time result
removes its two P5 alternatives without an additional M-age>=8 restriction.
The next distinct 530 claim is the whole [10,9,11] output prefix, using the
accepted nongrowth supplier and a first-three-only predecessor adapter. That
extension is not asserted as a theorem in this checkpoint. Researcher531 and
the coordinated553/563 owners retain the P9/O3/R branches. Global P196 and the
seven original whole-frontier obligations remain unresolved.
