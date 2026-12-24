# Next preserved epoch: input composition 和 loader draft

Status: PURE CONTROLS PASSED; native backend controls 和 composed worker review remain pending. No workflow or current worker source changes in this checkpoint.

epoch_inputs.py reuses the unchanged run-recovered.py parse/compose contract. It stages the original checked RUP additions intact, then separately justified necessary clauses. The compatibility input filename does not turn those necessary clauses into RUP-validated records; the component receipt keeps both counts 和 hashes separate. The intended sole supplement is the accepted Fourth-only1240-clause payload e8e2a3e6, SHA79dae1c8c995cccbfb1a27b18471dc7f25268f27d9575816037560d0550891ef, independently reviewed at51469682. No Fifth, outer profile, or charge cut is selected.

The loader preserves an actual add_clause Boolean root conflict, its clause index/hash/literals, 和 complete parsed header/count. It performs zero search calls. Parsing continues after conflict, so malformed remaining input still fails. A return status is COMPUTATIONAL ONLY; no Lean UNSAT claim is made. Original validated RUP input is never modified.

Twenty-three pure controls passed: exact literal gzip-composition bytes, component boundaries, malformed-input rejection, complete input validation after root conflict, 和 no search calls. The three actual Glucose4 zero-DPLL cases remain pending the existing cloud environment; local primary Python has no PySAT. The future workflow must require ALL_CONTROLS_PASSED before RUP/continuation. Current source7a7360e 和 live run51554029790 are unchanged.

Still required: freeze the final complete old prefix after actual termination; specialize the unchanged RUP validator to its exact f19e base/proof pins; compose the reviewed1240 clauses only after that validation; integrate explicit loader-conflict publication; add separate solve/capture/publication timings; use300s local captures 和900s remote publications; provide a longer workflow budget for large-prefix preflight. The original query region, IDs, candidate decoder, stored prior learning, native proof scope, storage reserves, 和 single-native-object contract must remain.

Prepared candidate emitter option2d9b650d is independently reviewed atabf56382. Canonical Acceptance is mainfb4abfdf. No concrete candidate or P196 verdict exists.
