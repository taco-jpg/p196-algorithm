# Actual local-alias elaboration repair

Original retry run 51676952996, job 159742732716, used source
9868c92437ef3e86e280fb404ccee3c3c97351ab. Its unchanged failure evidence
is retained at a69da68c92ac6f68bc2397260d94dd1464e10ffa. All original
metadata checks passed.

The sole Lean error was at projection line 252:4. Simplifying hs with hQone
left its Q U L 1 coefficient unchanged, while the expected Support coefficient
was zero. The local abbreviation U was columnSum d L; hQone still used the
unabbreviated expression. The original projection log has SHA256
d178d08ef33082c56eac23443443a59562ca961a3c566e91db00bd7d23c46c7f.

This source adds exactly:
`change Q U L 1 = 0 at hQone`
immediately after the public proof's existing let U declaration. This is the
same definitional-hypothesis pattern already accepted in the residual
composition. No public or private statement changes, no hypothesis is added,
and both original imported audits remain byte-identical.

The earlier explicit physical-support import repair is retained. Removing
the new change line recovers its exact 225aa9b6610877407f3f9f0c891524a307099095
source bytes. The earlier import-only source checkpoint remains unchanged.

The original 798a2e9852d266b41ac66bdbe05f513efd691fcd successful scalar build
products remain the retry's sole compiled-scalar input. That scalar must not
be rebuilt. Neither target has canonical native acceptance yet; both still
require the first fresh replay and original full-type/axiom audit.

Status: source-only repair checkpoint, no new native run. P196 unresolved.
