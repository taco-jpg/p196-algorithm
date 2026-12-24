# Held exact clock gate

This executable profile verifies only
`P196Research70.BDeltaOneClockResidue.actual196_delta_one_clock_mod_six`.
The source remains SHA256
`f6a68fb67ea8d487ec4e8062df9b20a859440780b0f53ff71439b1503cd19bdf`.
Its mathematical statement is unchanged. The padded consumer remains held.

The two required R13 components have actual successful compile, same-object
official replay, and imported axiom audits. Both objects are recovered from
artifact17798782439, run51662260380, commit647967ad. ExactValue's proof is in
that artifact's root receipt. FullWord's original proof, run51658255092 at
commit18757325, is preserved under `original_candidate_evidence/`; its original
receipt, source, controller, audit and logs are checked against the preserved
binding. The root compiler object must match all three original object hashes.
No original artifact download or old proof process is repeated.

The aggregate R13 run failed at the unrelated BMiddleActual parser error. This
profile does not relabel that failure and does not import BMiddleActual or
BMiddleProjection. It requires completion of each actual clock dependency.
The accepted generic module is not a clock import; its existing successful run
is only an explicitly reviewed prior workflow execution for deduplication.

The complete namespace contains85 modules:78 original accepted imports,2 actual
accepted R13 components,4 established legacy modules, and1 new clock module.
The78 original source/object/trace triples remain unchanged and are neither
compiled nor replayed. The two R13 objects are also reused without native work.

The workflow first performs the release/dedup check, then uses only standard
`actions/cache/restore@v4` with the exact full92af key and no prefix keys. An
exact hit must pass all original object/trace/toolchain combined keys and the
original ledger. A recovery requires a successful action, its exact primary
key output, empty hit/matched outputs, and no restored cache contents. A false
hit output, disabled cache, nonexact key, identity mismatch or action error
fails closed. No restricted cache API is used.

The frozen original Temporal carrier ZIP binds its unchanged source, object,
trace, original verification report and dependency ledger to the same full92af
accepted key. Temporal is reused with zero compilation, replay or new audit.
Only a recorded cache miss permits recovery of Arithmetic, PairWeights and Main.
Each receives strict Lean compilation, official same-object replay, and an
import-only audit covering its public declarations;40 legacy names are audited
on recovery. The existing Temporal22 audits are preserved as source metadata. Recovered objects are evidence-backed recovery, not new results; no
original Lake traces are fabricated. Cache-hit objects and any successfully
recovered objects remain exported even if a later stage fails.

The new clock theorem receives exactly three sequential native stages: strict
compilation with `-DwarningAsError=true`, official same-object replay, and an
exact import-only axiom audit. Limits are8GiB address space,64MiB OS stack,
600seconds CPU/wall per stage, and at most12 native processes including any
three-module recovery. Only propext, Classical.choice and Quot.sound are allowed.

`preparation_hold` remains true. Local source preflight and byte-identity reading
of the actual R13 artifact started zero native processes. The workflow is only
prepared for the existing finite ref; no child launch or ref update occurred.
An earlier clock attempt blocks repetition and requires explicit review.

The uploaded evidence has two roots: `release_check/` and `gate/`. The native
receipt is `gate/receipt.json`, with logs and candidate/legacy/imported-component
objects underneath `gate/`. Existing aggregate failures are preserved in
component provenance. No P196 resolution claim is made.
