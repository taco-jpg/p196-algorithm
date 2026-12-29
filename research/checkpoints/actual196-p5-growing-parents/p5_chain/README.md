# Growing P5 chain on three supplied orbit rows

P196 remains unresolved. This module composes the already checked growing-P5 profile, its physical width bounds, and the Q-to-R nongrowing classifier on the SAME supplied canonical rows.

## Theorem

Module P5GrowingThreeRowChain, namespace P196.Direct196Nongrowth.P5GrowingThreeRowChain.

The public theorem canonical_growing_p_five_three_row_chain takes three canonical digit functions:

- R represents orbit n (t-2), with width M.
- Q represents orbit n (t-1), with width N.
- P represents orbit n t, with width L.

The age hypothesis is t>=2. P has mirrored column prefix [5,4,15,9,z], z=13 or14. The actual terminal carry of the supplied Q row is explicitly assumed to be1.

The conclusion retains all of the following simultaneously:

- M=N and N+1=L.
- L>=10 and N>=9.
- z=14 implies L>=12 and N>=11.
- Q's fifth column9 implies L>=11 and N>=10.
- Both complete normalized maps R-to-Q and Q-to-P, with their exact nextWidth equalities.
- The complete original GrowingProfile for the supplied Q.
- The complete original NongrowingProfile for the supplied R, parameterized by that very Q's actual fourth and fifth columns.
- The derived QTarget prefix contract on that same Q.

The three R profiles remain [7,4,12,11,14], [7,4,12,11,18], and [7,4,12,16,8], with every low/reflected carry inherited from the checked classifier. This theorem does not assert that any profile occurs or that a remaining branch is impossible.

## Proof and retained hypotheses

growing_profile_q_target uses only cases of the original GrowingProfile. It has no axioms. Its target is Q0=14, Q1=9, Q2=5 and the exact TailCase of Q3,Q4.

The chain theorem invokes canonical_supplied_growing_width_bounds on the supplied Q,P. It invokes canonical_fourteen_nine_five_r_parents at time t-1 on the supplied R,Q, using the proved clock identity (t-1)-1=t-2. Both profiles and both full maps are returned together; the intermediate Q is never replaced by an existential witness.

Researcher436's separate age-based growth argument is neither imported nor assumed. The explicit actual growth premise remains visible in the statement. Every accepted supplier is reused without recompilation or replay.

## Verification and custody

The new source compiled on its first attempt. The official lean4checker replayed the same compiled object. The imported audit checks two fully expanded type contracts and all three public axiom reports. QTarget and its implication have no axioms; the canonical composition uses only propext, Classical.choice and Quot.sound.

The six dependency source/object pairs were hashed before and after every stage and remained unchanged. Only this new source and its imported audit were compiled. Exact commands, time costs, source snapshots, logs, provider identities and object hashes are preserved in logs/, history/, run_stage.py and RESULT.json.

The lossless deterministic gzip/base64 object transport is under transport/. The decoded bytes match the replayed object. Independent statement review is retained in STATEMENT_REVIEW.md and STATEMENT_REVIEW.json when received. This checkpoint is outside the active build and does not claim main integration or a full-repository build.
