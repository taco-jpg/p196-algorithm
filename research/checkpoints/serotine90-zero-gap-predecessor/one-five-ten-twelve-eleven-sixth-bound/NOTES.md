# One-five-ten-twelve-eleven sixth-output bound

The selected source states a generic upper bound of 15 for output column 5 when an admissible input of width at least 6 produces output columns 0 through 4 equal to [1,5,10,12,11]. A second full theorem immediately excludes output prefix [1,5,10,12,11,16].

## Exact logical scope

The bound has nine explicit arguments: v, V, admissibility, the input-width bound, and five exact output equations. The exclusion has those same nine arguments and the sixth-output equality. The complete imported audit contains both full examples, for nineteen explicit caller arguments in total.

V denotes the input width. No target-width substitution, canonical-orbit assumption, age threshold, independently supplied carry bit, or growth premise is hidden in the interface. The proof derives growth. In an actual history consumer, the selected physical predecessor and the full nextColumns join must still be supplied.

## Carry argument

The nongrowing head equation with output head 1 contradicts the positive leading coefficient in Admissible. For the growing clock, the outer equation forces v 0 = 10 and carry v 1 = 1.

The next four output equations, with the actual low and reflected carry recurrences, yield

    v 1 = 4 + 9 * carry v 2
    v 2 = 6 + 9 * carry v 3
    v 3 = 6 + 9 * carry v 4
    v 4 = 5 + 9 * carry v 5.

Both carry v 5 and carry v (V−5) are bounded by 1. Consequently the delayed sixth summand (v 4 + carry v (V−5)) mod 10 is at most 6. The other summand is a decimal residue, hence at most 9. Their sum is at most 15.

The argument permits low and reflected positions to coincide. Every literal emission and carry index is normalized explicitly, and the width assumption provides the range of all five helper calls.

## Source and supplier preservation

The only project import is the exact supplied Foundation source 8a865176625283648a8a20dd2411ed77670eb0a2. The private growing_next_emission helper is a byte-exact copy of the helper in Root's distinct 673f66619f52acd35fedf116da3c52bd00d17335 theorem. That donor source, its public theorem, and Foundation are not edited. The donor is not imported by the new module.

The complete inverse contains five whole-file creation pairs. It also records the private helper's exact before/after spans and both full public-header-to-example transformations. The two public types and all nineteen caller arguments are preserved literally in API.json and FULL_TYPES.json.

## Verification and limitations

Author262 is an executable, reproducible source check. It verifies exact bytes, imports, all full headers and applications, copied helper provenance, complete creation inverses, literal physical-index obligations, the source dependency graph, and the supplied finite necessary-equation diagnostic.

The supplied diagnostic's growing five-prefix traces all satisfy the same derived input profile and delayed bound. Its nongrowing trace has leading coefficient zero. These finite records are supporting checks only; they do not assert full-word realizability or replace the Lean proof.

One initial checker read the historical diagnostic using the enumerator's field name layerCounts. The actual saved diagnostic uses counts. A one-span checker-only correction is retained with its full initial verifier; no Lean or audit byte changed.

The source and full imported audit have not been compiled in this packet. No axiom output, kernel receipt, accepted object, provider acquisition, or native run is claimed. The next useful validation is an authorized native compilation and full imported audit after independent source review.

## Existing-source check

Two bounded default-branch searches, the held source cache, the exact-prefix scan of 192 current issue505 comments, and Current Gaps' cached supplier check found no identical bound. This is a bounded coordination and source check, not an exhaustive novelty claim. The new generic bound is separate from Current Gaps' actual a=b=0 history composition.
