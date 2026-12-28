# Matched ancestor return from the uniform P16 phase

The checked endpoint keeps the same actual admissible A, P, and U rows and their two growing reverse-and-add steps. At an interior index, a uniform RunFrame with P_i = 16 and ancestor base between7 and9 forces P_(i+1) = 11, preserves the entire RunFrame, and returns the matched ancestor base to the interval2..4 via base_next = 11 - base.

The proof reuses the existing uniform P16 transition and matched ancestor carry transfer for bases7 and8. A short closed carry case argument handles base9. The public theorem does not assume a next U value or a next matched ancestor relation.

The literal imported audit expands RunFrame, Frame, and Matched. Current compile, official kernel replay, and audit all pass under the same1CPU,8GiB,60second,64MiB stack limits. All17 dependency objects remain unchanged. Only propext, Classical.choice, and Quot.sound occur.

The initial failed compile is retained in failed_attempt1. Its sole diagnostic was an unused private bound name with warnings treated as errors. The repair changed that private name to _hA; no public hypothesis or conclusion changed.

This conditional component does not settle the complete P196 conjecture. The original full196 consumer is not compiled here, and independent component review remains pending.
