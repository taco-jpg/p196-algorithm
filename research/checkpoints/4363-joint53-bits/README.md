# Inactive Joint53 bit projection

This packet projects the existing joint outer support at actual phases53,133,213. For second coefficient y and third coefficient z, JointPair implies bit2(y)=bit3(z) OR bit4(z), where bits use the original little-endian natural-value encoding.

The three necessary clauses are:
- y2 OR NOT z3
- y2 OR NOT z4
- NOT y2 OR z3 OR z4

The excluded Lean consumer has two endpoints in W20ScalarT240.OuterJoint53Bits: joint_pair_bit_predicate and caps_bit_predicate. Its actual-cap premise is original capsB width rows=true, width>=3 and k:Fin3. The predicate explicitly contains the equality and all three clauses. It is only an implication from JointPair; no converse or surviving-pair realization is claimed.

The imported JointPair/caps_pair_domain source is eae1efdeedf824aa795c7ab8eff11713138589dc. Its mathematical gate51581376289/job159423986038 passed2 fresh official replays and3 audits; the later workflow reference audit failed. Root owns its canonical reconciliation. This new bit leaf remains source-only until its own canonical receipt passes.

The control workflow performs no Lean compilation, solver call, unit propagation or physical-prefix census. It reads the immutable original4.96MB input archive (Git blob941bb5279ef9fdf094c77d97358f63b5d4356804, SHA256f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777). Only the already pinned pure norm/truth/value helper definitions are reused. The original builder is never imported or executed.

Every actual row is bound independently to X[t][1] and X[t][2], the original domain masks and original SAT bit arrays. Small direct Boolean and value/bit controls check the emitted clauses. These are not a new graph census. The original query, its34 completed-prefix blockers, existing learned clauses and live epoch are untouched.

Generated files are an INACTIVE nine-clause, zero-new-variable supplement, its exact mapping extract and a source-bound control receipt. No payload becomes active merely because these controls pass. Existing main proof files, active workflows and the verifier are unchanged. Root coordinates this consumer in issue481 comment8031612083.
