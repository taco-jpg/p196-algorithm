# Nine proof-body output qualifications

This is a narrow name-resolution correction to the original8c94 source.
Only nine calls inside the private canonical_forward_cases proof change from
`output` to `DecimalDigits.output`. Both public endpoint statements and the
entire imported audit remain byte-identical.

Concrete evidence: the original History bridge, with the same enclosing
namespace and imported Basic API, failed native compilation because unqualified
output resolved to the Nat-argument function instead of DecimalDigits.output.
Actual run51672340922, job159727539783, target-build log SHA256:
29e238c3a27f9b024522690fb52eb110b4e57976af4d108d380f1dc0fc3e00d2.

The History repair belongs exclusively to frontier_selection. This checkpoint
changes only the residual composition's private transport to avoid repeating
the same demonstrated obstruction. There has been no native attempt for this
residual composition and no acceptance is claimed.

Original source commit:8c94a6ec864d0e162c67f04322d6ced72f9f7ab8
Original source SHA256:5d6ae6e2f7a4db6e6f636d79fe05adf0c58fcd8a6f8e7d20cf25fb82a85092a2
Qualified source SHA256:977887b2a646fb0497e261b9c2d5fef43797ae4894b80d1a8c63d1dbd4b660f5
Qualified source bytes:10728
Unchanged audit SHA256:1a2ffdb0c1fa56803fca51b4f3720d6cdabeb07cfae714be0d34605232207a8f
Public endpoint count remains2. No hypothesis, conclusion, step offset, width,
carry, incoming predecessor, or dependency assumption has changed.
