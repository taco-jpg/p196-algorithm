# OneNineTwelve off-diagonal incoming profile

Status: COMPLETE UNCOMPILED LEAN SOURCE. Independent review 和 native compilation pending. Original196 remains UNDECIDED.

## Exact mathematical change

For a canonical representation of an actual decimal196 orbit state with outer folded-column prefix [1,9,12], the candidate returns the complete existing1912 predecessor profile with the additional condition u + v = 1. Both off-diagonal cases (0,1) 和 (1,0) remain. The existing canonicality, admissibility, width, growth, complete column join, prefix, carry ports, 和 short-width implications are retained literally.

The public inputs are k, W, d, canonicality, 和 the three prefix equalities. Positive time 和 a width lower bound are derived internally. The accepted numeric width bounds give W >= 3. At W = 3, folded-column symmetry contradicts the outer entries 1 和 12. Thus W >= 4; the existing numeric upper width bound implies k > 0.

The existing1912 theorem then selects one canonical predecessor r at exactly k - 1. Its prefix is [10,8+9*u,4+9*v]. On this SAME r, the pending104 obstruction eliminates u=v=0; the pending101713 obstruction eliminates u=v=1. The remaining binary cases give u+v=1. The proof retains the selected r, L, u, v, t throughout.

## Exact scope 和 verification

The source contains one public theorem with a complete proof, plus a complete imported-type audit with seven caller arguments. The author checker verifies exact full-type projection back to the old1912 endpoint: restore the old positive-time 和 width inputs, then remove exactly u+v=1. All other profile text is identical.

The 26 passing source checks establish source consistency; Lean acceptance remains pending. The three mathematical imports1912,104,101713 are explicitly marked native pending. The source is excluded from the verified build through its checkpoint .lean.txt location. The current16-module native cohort excludes this consumer.

## Reproduction

SOURCE_INPUTS.json preserves all four complete dependency sources 和 their content pins. check_source.js exports checkConsumer(I,P,H); LEAN_TEXT.js supplies declaration, audit, 和 explicit-argument parsers. H is the existing UTF-8 Git/SHA-256 integrity helper. SOURCE_CHECKS.json preserves the exact author result. A future native run must compile the pending imports first, strictly compile this module, replay the same object with the official Lean checker, 和 compile the complete imported audit with allowed-axiom inspection.

## Remaining obligation

Obtain independent source review, then actual Lean4.19 verification after all pending imports are accepted. This candidate narrows one actual predecessor family; it does not provide an original196 entry, First228 witness, closed invariant, or proof of P196.

## Preventive Std compatibility correction

Independent review requested replacement of the initial by_contra tactic with explicit Decidable.byContradiction 和 intro. The sole proof-line replacement preserves the full public type, audit, 和 all other source text. This is a preventive source revision; a measured Lean failure is not claimed. REVIEW_RESPONSE.json preserves both exact versions 和 the qualification.
