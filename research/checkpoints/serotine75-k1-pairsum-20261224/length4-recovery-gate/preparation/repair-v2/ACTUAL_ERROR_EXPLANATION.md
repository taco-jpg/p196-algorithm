# LengthTransport4 proof repair v2

Status: proof source repaired; compilation, official replay 和 imported audit of the repaired bytes have not run.

## Actual failure

Run51688138269, job159779689120, source commitba6b9eaffefaf09db30f087f1bfc8e9321a3922d performed one strict compilation. It exited1 after0.768152795 seconds. Artifact17810360874 contains the complete diagnostics. The first two public endpoints printed standard axiom dependencies, but the failed module produced no accepted target object. The last two endpoint reports include compiler-recovery `sorryAx`; these reports are failure diagnostics, not accepted proofs. There is no source `sorry` or added axiom. Replay 和 imported audit did not start.

The complete log reports three goals, confined to two private helpers. The original source, every public proof body, all15 declaration headers, the program definition, imports, options 和 both original/executed audit files are preserved outside the narrow proof insertions.

## Returned mask functions

At original line152, simplification already makes the lattice test 和 final parity guard identical. The only remaining difference is between the partially applied row functions `nextMask frame_u S` 和 `nextMask frame_v S` inside `some`.

The repair proves their equality locally by `funext j`. At a supplied coordinate, the existing definitions of `nextMask`, `rawNextMask`, `possible`, both selectors 和 both scans simplify using the already-derived source-parity equality `ho`, target-parity equality `ht` 和 half-shift equality `hs`. The local equality is then used to rewrite the returned row in the original outer `oneStep` proof.

This is a derived equality. It adds no transition-equivalence premise. Both unconditional first-row inserts, the lattice intersection test, all selector cases, the final parity rejection 和 the returned row remain governed by the unchanged accepted definitions. The existing `g ≤ 1` hypothesis is unchanged.

## Initial-mask base projections

At original lines207 和195, the residual expressions differ only in the projections `(programAtLength L A N).base` 和 `(programAtLength L A M).base`, respectively below `fullMask` 和 `evenMask`.

The unchanged `programAtLength` updates only `initialLength` in `loadedProgram L A`; both base projections reduce definitionally to `L.base`. A direct `rfl` after each existing simplification closes the corresponding residual. No base-equality assumption or additional hypothesis is introduced.

## Exact delta 和 verification boundary

The repair adds246 bytes at four insertion sites inside `oneStep_eq_of_parity` 和 `same_clock_initialMask`. The resulting source is12101 bytes, SHA-256 `4bb2d9bf614aa64927f0e7be98e56c9ddf9182d89902fe272acfc50794b232e8`.

`LengthTransport.proof-body.patch` records the exact two-hunk delta. `INVERSE_DELTA.json` records four unique inverse replacements. The metadata verifier restores the complete original11855-byte source, SHA-256 `eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa`, byte-for-byte. It also checks all four complete public headers, unchanged public proof bodies, unchanged definition, unchanged remaining private proofs 和 both audit identities.

This packet contains no native result for the repaired source. Root88 fence2 remains the sole verifier. The existing same-clock finite-window specification is unchanged; physical trajectory agreement, actual196 membership 和 the original decimal196 conjecture remain separate unresolved obligations.
